module

public import Proofs.Beal.VariableOrbitRoomCubicColumns
import Mathlib.Tactic

/-! # Uniform independence of the cubic coefficient rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicMinor
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Finset VariableOrbitRoomCubicColumns

/-- A right inverse times six for the eight highest columns. -/
def adj : Fin 8 → Fin 8 → ℤ := ![
    ![1,0,2,-2,1,0,0,1],
    ![-1,0,-5,5,2,-3,3,-4],
    ![-4,6,4,-7,-4,3,-6,2],
    ![8,-21,1,11,-16,12,-3,11],
    ![0,18,-9,-6,30,-18,12,-15],
    ![-19,24,13,-19,8,-9,3,-10],
    ![24,-60,-9,45,-57,33,-27,39],
    ![6,30,3,-30,21,-6,21,-27]]

def high (t : Fin 8) : Fin 16 := ⟨t.val+8,by omega⟩

theorem minor (i j : Fin 8) :
    ∑ t, B i (high t) * adj t j = if i=j then 6 else 0 := by
  have h : ∀ i j, ∑ t, B i (high t) * adj t j = if i=j then 6 else 0 := by
    decide +kernel
  exact h i j

variable {F : Type*} [Field F]

theorem recover (six : (6:F) ≠ 0) (c : Fin 8 → F)
    (zero : ∀ j : Fin 16, (∑ i, c i * (B i j:F)) = 0) (j : Fin 8) :
    c j = 0 := by
  have id : ∑ t, (∑ i, c i * (B i (high t):F)) * (adj t j:F) = c j * 6 := by
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,←Int.cast_mul,←Int.cast_sum,minor]
    simp [mul_ite]
  have rel : c j * 6 = 0 := id.symm.trans (by simp [zero])
  exact (mul_eq_zero.mp rel).resolve_right six

theorem independent {V : Type*} [AddCommGroup V] [Module F V]
    (six : (6:F) ≠ 0) {x : Fin 16 → V} (li : LinearIndependent F x) :
    LinearIndependent F (fun i => ∑ j, (B i j:F) • x j) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h
  apply recover six c
  apply Fintype.linearIndependent_iff.mp li (fun j => ∑ i, c i * (B i j:F))
  simp_rw [sum_smul,mul_smul]
  rw [sum_comm]
  simp_rw [←Finset.smul_sum]
  exact h

#print axioms minor
#print axioms independent

end
end Proofs.Beal.VariableOrbitRoomCubicMinor
