module

public import Proofs.Beal.VariableOrbitRoomFourthJoint
public import Proofs.Beal.VariableOrbitRoomFourth
public import Proofs.Beal.VariableOrbitRankFamily
import Mathlib.Tactic

/-! # A fourth-power determinant criterion and arbitrary multiples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFourthFamily
noncomputable section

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
open VariableOrbitRoomFourthJoint (End)

variable (finish : End p q) (laws : Laws)
include finish laws

theorem signed (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (limit : Limit E a.h) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,a.h.odd⟩
  obtain ⟨w,hw⟩ := root a.h
  obtain ⟨g,gen⟩ := primitive_generator q
  have ord := (GaloisField.finrank q (positive a.h).ne').symm
  intro x y z nz prim
  exact VariableOrbitRoomFourthJoint.signed E (IsCyclotomicExtension.zeta_spec p ℚ B)
    hw ord gen finish laws a real limit nz prim

theorem integer (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (fourth : ¬q^4 ∣ (delta a.h).natAbs) : Excluded p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  intro x y z nz prim
  exact signed finish laws a real (VariableOrbitRoomFourth.limit E a.h laws fourth) nz prim

theorem multiples (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (fourth : ¬q^4 ∣ (delta a.h).natAbs) {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableMultiples.multiples (p:=p) (q:=q) (fun nz prim => integer finish laws a real fourth nz prim)
    (hp.out.odd_of_ne_two a.h.odd.ne') ha hd hc sig eq

#print axioms signed
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitRoomFourthFamily
