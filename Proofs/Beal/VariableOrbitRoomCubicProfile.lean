module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic

/-! # The cubic error in the square variable -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicProfile
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial

variable {K : Type*} [Field K]

/-- Odd part after removing the three common factors Z, X and X^(2g). -/
def e (t A B H : K) : K[X] :=
  C (-2*H)*(X-C (t^2))^3 + C (2*A*(A^2-2*t*B))*(X-C (t^2))^2 -
    C (8/3*A^3)*X*(X-C (t^2))

theorem degree (t A B H : K) : (e t A B H).natDegree ≤ 3 := by
  unfold e
  compute_degree

theorem leading (t A B H : K) : (e t A B H).coeff 3 = -2*H := by
  have small : (C (8/3*A^3)*X*(X-C (t^2))).natDegree ≤ 2 := by compute_degree
  have top : ((X-C (t^2))^3).coeff 3 = 1 := by
    have m := (monic_X_sub_C (t^2)).pow 3
    have h := m.coeff_natDegree
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at h
  rw [e,coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt small (by decide)),
    coeff_C_mul,coeff_C_mul,top,coeff_eq_zero_of_natDegree_lt]
  · ring
  · rw [natDegree_pow,natDegree_X_sub_C]; decide

#print axioms degree
#print axioms leading

end
end Proofs.Beal.VariableOrbitRoomCubicProfile
