module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reciprocal prime factors and the totient ratio -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBTPhi
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Finset

def cost (d : ℕ) : ℝ := ∑ r ∈ d.primeFactors, (r:ℝ)⁻¹

private theorem lower (S : Finset ℕ) (pos : ∀ r ∈ S, 0<r) :
    1 - (∑ r ∈ S, (r:ℝ)⁻¹) ≤ ∏ r ∈ S, (1 - (r:ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    have rp := pos r (mem_insert_self r S)
    have le : (r:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast rp)
    rw [sum_insert hr,prod_insert hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ih fun s hs => pos s (mem_insert_of_mem hs)) (sub_nonneg.mpr le))
    have ht : 0 ≤ (r:ℝ)⁻¹ * ∑ s ∈ S, (s:ℝ)⁻¹ := by positivity
    linarith

theorem bound {d : ℕ} (pos : 0<d) :
    1 - cost d ≤ (d.totient:ℝ) / d := by
  have eq := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at eq
  rw [eq,mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact lower _ (fun _ => Nat.pos_of_mem_primeFactors)

#print axioms bound

end
end Proofs.Beal.VariableOrbitBTPhi
