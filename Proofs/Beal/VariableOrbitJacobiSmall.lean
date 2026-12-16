module

public import Proofs.Beal.VariableOrbitJacobiInterior
public import Proofs.Beal.VariableOrbitJacobiAxisClassify
import Mathlib.Tactic

/-! # Uniform conductor range with only the interior global tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiSmall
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

open VariableOrbitJacobiInterior (Laws Middle Empty)
open VariableOrbitJacobiAxisDenominator (certificate)
open VariableOrbitJacobiAxisClassify (criterion)

def Tests : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  p≤47 ∧ Odd d₀ ∧ (p=11 → q≠3) ∧ (p=23 → q≠3) ∧
  (p<q → VariableAwaySlope.Sound p q) ∧
  VariableDiagonalSieve.Tests hv q ∧
  (∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c) ∧
  (∀ t (i : U), Shift D.range t D.odd (primitive D.hw (Units.ne_zero i))) ∧
  ∀ t, Middle D t

theorem reduce (H : Tests D) :
    ∃ W, VariableOrbitJacobiInterior.Tests {D with L:=W} := by
  obtain ⟨small,deg,e,f,slope,sieve,digits,vis,blocks⟩ := H
  obtain ⟨W,test⟩ := certificate D.range.odd small D.range.ne.symm D.odd rfl deg f
  have axis := (criterion D.range.odd small D.range.ne.symm D.odd rfl).mpr ⟨deg,e,f⟩
  have score := (VariableOrbitJacobiAxisTest.criterion D.range.ne.symm D.odd rfl test).mp axis
  exact ⟨W,test,slope,sieve,digits,score,vis,blocks⟩

variable (laws : Laws)
include laws

theorem integer (H : Tests D) : Excluded p q := by
  obtain ⟨W,H'⟩ := reduce D H
  exact VariableOrbitJacobiInterior.integer {D with L:=W} laws H'

theorem multiples (H : Tests D) {A W C x y z' : ℕ}
    (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableMultiples.multiples (integer D laws H)
    (hp.out.odd_of_ne_two D.range.odd.ne') a b c sig eq

#print axioms reduce
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitJacobiSmall
