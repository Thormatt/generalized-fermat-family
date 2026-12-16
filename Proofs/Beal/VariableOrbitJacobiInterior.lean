module

public import Proofs.Beal.VariableOrbitJacobiFamily
public import Proofs.Beal.VariableOrbitArtinEarly
public import Proofs.Beal.VariableOrbitRaySmallSplit
import Mathlib.Tactic

/-! # Automatic endpoint tests in the canonical prime family -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiInterior
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiFamily (Data positive)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRaySmallTests (Early)
open VariableOrbitRaySmallCriterion (Witness)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)
set_option maxHeartbeats 5600000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "K" => GaloisField q d₀
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B


variable (D : Data p q)

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ


open VariableOrbitRaySmallSplit (Interior)
open VariableOrbitRaySmallList (Invisible)
open VariableCusp (Branch)

structure Laws : Prop where
  base : VariableOrbitJacobiLinux.Laws
  detect : VariableOrbitArtinDetect.Detect

def Middle (t : Branch) : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  ∃ (M : Type) (_ : Field M) (_ : Finite M) (_ : CharP M q) (i : K →+* M),
    VariableSplitSamples.Solves q i ∧ Interior E D.range hv t D.hw i D.gen

def Empty (t : Branch) : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  ∀ l c, 1<l → l<q-1 → ¬ Invisible E D.range hv t D.hw D.gen l c

theorem middle (t : Branch) (kill : Empty D t) : Middle D t := by
  obtain ⟨M,fl,fin,ch,i,solves⟩ := VariableSplitSamples.finite_extension q K
  exact ⟨M,fl,fin,ch,i,solves,fun l c lo high bad => (kill l c lo high bad).elim⟩

theorem at_three (eq : q=3) (t : Branch) : Middle D t := by
  apply middle
  intro l c lo upper
  omega

def Tests : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  Certificate q (-1:U) D.L ∧
  (p<q → VariableAwaySlope.Sound p q) ∧
  VariableDiagonalSieve.Tests hv q ∧
  (∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c) ∧
  (∃ y : ZMod p, score q d₀ y≠0) ∧
  (∀ t (i : U), Shift D.range t D.odd (primitive D.hw (Units.ne_zero i))) ∧
  ∀ t, Middle D t

variable (laws : Laws)
include laws

theorem reduce (H : Tests D) : VariableOrbitJacobiFamily.Tests D := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  obtain ⟨weights,slope,sieve,digits,axis,vis,blocks⟩ := H
  refine ⟨weights,slope,sieve,digits,axis,vis,?_,?_⟩
  · intro t
    exact VariableOrbitArtinEarly.early E D.range D.hw (GaloisField.finrank q
      (positive D.range).ne').symm hv t D.gen laws.base.artin laws.detect weights
  intro t
  obtain ⟨M,fl,fin,ch,i,solves,inside⟩ := blocks t
  exact ⟨M,fl,fin,ch,i,solves,VariableOrbitRaySmallSplit.blocks E D.range hv t D.hw i D.gen
    weights inside⟩

theorem integer (H : Tests D) : Excluded p q :=
  VariableOrbitJacobiFamily.integer D laws.base (reduce D laws H)

theorem multiples (H : Tests D) {A W C x y z' : ℕ}
    (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableMultiples.multiples (integer D laws H)
    (hp.out.odd_of_ne_two D.range.odd.ne') a b c sig eq

#print axioms middle
#print axioms at_three
#print axioms reduce
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitJacobiInterior
