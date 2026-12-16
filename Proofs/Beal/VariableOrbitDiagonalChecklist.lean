module

public import Proofs.Beal.VariableOrbitDiagonalEntry
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # Use the existing trace checklist after restricted diagonal entry -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitDiagonalChecklist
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


open VariableOrbitJacobiInterior (Laws Middle)

def Tests : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  Certificate q (-1:U) D.L ∧
  (p<q → VariableAwaySlope.Sound p q) ∧
  VariableOrbitDiagonalRestricted.Tests hv q ∧
  (∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c) ∧
  (∃ y : ZMod p, score q d₀ y≠0) ∧
  (∀ t (i : U), Shift D.range t D.odd (primitive D.hw (Units.ne_zero i))) ∧
  ∀ t, Middle D t

variable (laws : Laws)
include laws

theorem ready (H : Tests D) :
    let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
    VariableOrbitRayTraceChecklist.Ready E D.range hv D.odd D.hw D.gen := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  obtain ⟨weights,slope,sieve,⟨d,A,c,dual⟩,⟨y,score⟩,vis,blocks⟩ := H
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := D.odd
    omega
  obtain ⟨classes,detect⟩ := VariableOrbitRayUnitFoldTest.both hv D.range.ne large d dual
    (laws.base.real p D.large B)
  have degree := (GaloisField.finrank q (positive D.range).ne').symm
  have odd : Odd (Module.finrank (ZMod q) K) := by
    rw [←degree]
    exact Nat.not_even_iff_odd.mp fun ev => score (VariableOrbitJacobiAxisFold.even ev y)
  refine ⟨VariableOrbitDiagonalEntry.enter hv D.range D.odd slope weights sieve classes detect,
    degree,VariableOrbitRayLinux.trace_pq laws.base.artin p q _ E,
    (VariableOrbitJacobiAxisTest.criterion D.range.ne.symm D.odd degree weights).mpr ?_,
    VariableOrbitJacobiInfinity.conjugation D.range.odd D.odd odd degree weights,vis,?_⟩
  · rw [←degree]
    exact ⟨y,score⟩
  intro t
  apply VariableOrbitRaySmallCriterion.inputs E D.range hv t D.hw D.gen
  · exact VariableOrbitArtinEarly.early E D.range D.hw degree hv t D.gen
      laws.base.artin laws.detect weights
  obtain ⟨M,fl,fin,ch,i,solves,inside⟩ := blocks t
  exact ⟨M,fl,fin,ch,i,solves,VariableOrbitRaySmallSplit.blocks E D.range hv t D.hw i D.gen
    weights inside⟩

theorem integer (H : Tests D) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  intro a b c nz hg
  exact VariableOrbitRayTraceChecklist.integer E D.range hv D.odd D.hw D.gen (ready D laws H) nz hg

#print axioms ready
#print axioms integer

end
end Proofs.Beal.VariableOrbitDiagonalChecklist
