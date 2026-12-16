module

public import Proofs.Beal.VariableOrbitRoomCubicQuotient
public import Proofs.Beal.VariableMarks
import Mathlib.Tactic

/-! # The common vector from the reversed quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicVector
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial Finset
open VariableCusp (mark)
open VariableOrbitRoomCubicQuotient (quotient top)

variable {K : Type*} [Field K]

/-- Only entries with i < g contribute to the mark. -/
def b (g : ℕ) (t A B H : K) (i : ℕ) : K :=
  -(quotient g t A B H).coeff (g-1-i)

theorem first {g : ℕ} (pos : 0<g) (t A B H : K) : b g t A B H 0 = 2*H := by
  rw [b,Nat.sub_zero,top pos,neg_mul,neg_neg]

theorem expand (Q : K[X]) {n : ℕ} (small : Q.natDegree < n) :
    Q.comp (X^2) = ∑ j ∈ range n, C (Q.coeff j) * X^(2*j) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' small]
  simp only [Polynomial.sum_comp,mul_comp,C_comp,X_pow_comp,pow_mul]

theorem formula {g : ℕ} (pos : 0<g) (t A B H Z : K) :
    -mark g (fun i => Z*b g t A B H i) =
      C Z * (quotient g t A B H).comp (X^2) := by
  have lt : (quotient g t A B H).natDegree < g := by
    have := VariableOrbitRoomCubicQuotient.degree g t A B H
    omega
  rw [expand _ lt,Finset.mul_sum,←sum_range_reflect,mark,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp [b,mul_assoc]

#print axioms first
#print axioms formula

end
end Proofs.Beal.VariableOrbitRoomCubicVector
