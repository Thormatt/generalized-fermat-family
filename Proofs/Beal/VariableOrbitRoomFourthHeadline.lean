module

public import Proofs.Beal.VariableOrbitRoomCubicInfinity
public import Proofs.Beal.VariableOrbitRoomFourthFamily
import Mathlib.Tactic

/-! # A fourth-power determinant test from the eight-point cubic obstruction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFourthHeadline
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomCapacity (Limit)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableMultiples (Excluded)
set_option maxHeartbeats 6800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 220000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

open VariableOrbitJacobiFamily (positive root)
open VariableOrbitCompositeFamily (primitive_generator)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ
open VariableOrbitCMDeterminant (delta)
open VariableOrbitRankAudit (count)
open VariableOrbitRoomCubicInfinity (exclude)

variable (laws : Laws)
include laws

theorem signed (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (limit : Limit E a.h) : Excluded p q :=
  VariableOrbitRoomFourthFamily.signed exclude laws a real limit

theorem of_count (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (bound : count E a.h ≤ q^3) : Excluded p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  intro x y z nz prim
  exact signed laws a real (VariableOrbitRoomCapacity.of_count E a.h laws bound) nz prim

theorem integer (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (fourth : ¬q^4 ∣ (delta a.h).natAbs) : Excluded p q :=
  VariableOrbitRoomFourthFamily.integer exclude laws a real fourth

theorem multiples (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (fourth : ¬q^4 ∣ (delta a.h).natAbs) {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableOrbitRoomFourthFamily.multiples exclude laws a real fourth ha hd hc sig eq

#print axioms signed
#print axioms of_count
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitRoomFourthHeadline
