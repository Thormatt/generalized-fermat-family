module

public import Proofs.Beal.VariableOrbitCancelBase
import Mathlib.Tactic

/-! # A degree bound for the crossed shift polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelDegree
noncomputable section

open Finset Polynomial
open VariableCusp (Branch)
open VariableOrbitCancelBase (part den cross limits)

theorem side {q a b : ℕ} [Fact q.Prime] (br : Branch) :
    (part q br a * den q b).natDegree ≤ 2*q*(a+b) := by
  rw [mul_add]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · unfold part
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.mul_le_mul_right a (limits br hi).2.le)
  · unfold den
    exact (natDegree_sub_le ..).trans (max_le (by simp) (by rw [natDegree_X_pow]))

theorem bound {q a b : ℕ} [Fact q.Prime] (br : Branch) :
    (cross q br a b).natDegree ≤ 2*q*(a+b) := by
  apply (natDegree_sub_le ..).trans
  exact max_le (side br) (by rw [add_comm a b]; exact side br)

#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelDegree
