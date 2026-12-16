module

public import Proofs.Beal.VariableOrbitMassIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # A bound for the integral rows throughout the closed unit disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassCircle
noncomputable section
set_option maxHeartbeats 1200000

open Finset Polynomial
open VariableOrbitMassIntegral (F lifted estimate)

theorem abs (w : ℤ) : ‖(w:ℂ)‖ = (w.natAbs:ℝ) := by
  rw [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

variable {p n L : ℕ} [NeZero p]

theorem bound (g : (ZMod p)ˣ) (hn : 0<n) (large : max p n ≤ L)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((F g n).map (Int.castRingHom ℂ)).eval z‖ ≤ (L:ℝ)^(4*n+1) := by
  simp only [F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    Int.coe_castRingHom,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (p-1), (L:ℝ)^(4*n) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
      rw [abs]
      exact_mod_cast (estimate hn large (ZMod.val_lt ((g^i : (ZMod p)ˣ) : ZMod p)).le).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,pow_succ']
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_trans (Nat.sub_le p 1) (max_le_iff.mp large).1)) (by positivity)

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassCircle
