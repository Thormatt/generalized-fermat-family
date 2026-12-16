module

public import Proofs.Beal.VariableOrbitCompositeFamily
public import Proofs.Beal.VariableOrbitRayShiftLarge
public import Proofs.Beal.VariableAwayCriterion
import Mathlib.Tactic

/-! # Three linear conditions for fixed right exponent and sufficiently large odd order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionFamily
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

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ


open VariableOrbitJacobiInterior (Laws)
open VariableOrbitCompositeKill (Table)


structure Automatic (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  large : 5≤q
  lt : q<p
  scalars : VariableSlope.ScalarTests p q
  degree : Odd (orderOf (q:ZMod p))
  size : q≤orderOf (q:ZMod p)
  axis : ∃ y : ZMod p, score q (orderOf (q:ZMod p)) y≠0

structure Linear (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  weights : ∃ W, Certificate q (-1:(ZMod p)ˣ) W
  digits : ∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c
  table : ∀ h : p≠q, Table h

theorem tests (a : Automatic p q) (l : Linear p q) :
    VariableOrbitCompositeFamily.Tests p q := by
  have big := a.large
  have lt := a.lt
  have h : VariableAwayFields.Range p q := ⟨lt.ne,by omega⟩
  have odd := hq.out.odd_of_ne_two (by omega)
  refine ⟨⟨by omega,h,odd,fun e => (lt.not_ge e.le).elim,?_,l.digits,?_,
    l.table h.ne.symm⟩,l.weights,a.axis⟩
  · exact VariableAwayCriterion.of_scalar hv (by omega) a.scalars
  intro t w hw
  exact VariableOrbitRayShiftLarge.visible h t odd hw a.degree a.size

theorem integer (laws : Laws) (a : Automatic p q) (l : Linear p q) : Excluded p q :=
  VariableOrbitCompositeFamily.integer laws (tests a l)

theorem multiples (laws : Laws) (a : Automatic p q) (l : Linear p q)
    {A W C x y z' : ℕ} (sa : A≠0) (sb : W≠0) (sc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableOrbitCompositeFamily.multiples laws (tests a l) sa sb sc sig eq

#print axioms tests
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitProgressionFamily
