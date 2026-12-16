module

public import Proofs.Beal.VariableOrbitRoomScoreFourth
public import Proofs.Beal.VariableOrbitRoomFourthHeadline
import Mathlib.Tactic

/-! # A four-layer scalar test for signed exclusion and multiples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScoreFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankArithmetic (Preliminary)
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
open VariableOrbitRoomScoreFourth (cost zeros criterion fourth)
open VariableOrbitCMDeterminant (delta)

def Pass (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime) (a : Preliminary p q),
    row p q (q-1) ∣ P p q ∧ cost a.h 4 < 4

theorem pass (a : Preliminary p q) :
    Pass p q ↔ row p q (q-1) ∣ P p q ∧ ¬q^4 ∣ (delta a.h).natAbs := by
  rw [criterion a.h a.cop,not_le]
  exact ⟨fun ⟨_,_,_,ok⟩ => ok,fun ok => ⟨hp,hq,a,ok⟩⟩

variable (laws : Laws)
include laws

theorem exclusion {p q : ℕ} (yes : Pass p q) : Excluded p q := by
  obtain ⟨_,_,a,re,lt⟩ := yes
  intro x y z nz prim
  exact VariableOrbitRoomFourthHeadline.integer laws a re
    ((criterion a.h a.cop 4).not.mpr lt.not_ge) nz prim

theorem integer (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (low : zeros a.h 1 + zeros a.h 2 + zeros a.h 3 + zeros a.h 4 < 4) : Excluded p q :=
  VariableOrbitRoomFourthHeadline.integer laws a real ((fourth a.h a.cop).mpr low)

theorem multiples (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (low : zeros a.h 1 + zeros a.h 2 + zeros a.h 3 + zeros a.h 4 < 4)
    {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableOrbitRoomFourthHeadline.multiples laws a real ((fourth a.h a.cop).mpr low) ha hd hc sig eq

#print axioms pass
#print axioms exclusion
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitRoomScoreFamily
