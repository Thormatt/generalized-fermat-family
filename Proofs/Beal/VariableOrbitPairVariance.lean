module

public import Proofs.Beal.VariableOrbitPairDiagonal
import Mathlib.Tactic

/-! # A product residue spread bound by two additive variances -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairVariance
noncomputable section

open Finset
open VariableOrbitPairUnique (products squares)
open VariableOrbitBridgeVariance (hits V)
open VariableOrbitPairResidue (spread spread_eq)
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime)
include pr

theorem centered (x : ZMod p) :
    VariableOrbitPairResidue.hits Q x - (Q.card:ℝ)^2/p =
      2*(hits (products Q) x - ((products Q).card:ℝ)/p) -
       (hits (squares Q) x - ((squares Q).card:ℝ)/p) := by
  rw [eq_sub_of_add_eq (VariableOrbitPairDiagonal.identity Q pr x),
    eq_sub_of_add_eq (VariableOrbitPairDiagonal.size Q pr)]
  ring

theorem bound : spread Q p ≤ 8 * V (products Q) p + 2 * V (squares Q) p := by
  rw [spread_eq,VariableOrbitBridgeVariance.identity,VariableOrbitBridgeVariance.identity,
    mul_left_comm (8:ℝ) (p:ℝ),mul_left_comm (2:ℝ) (p:ℝ),←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [centered Q pr]
  exact (show ∀ a b : ℝ, (2*a-b)^2 ≤ 8*a^2 + 2*b^2 from
    fun a b => by nlinarith only [sq_nonneg (2*a+b)]) _ _

#print axioms centered
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairVariance
