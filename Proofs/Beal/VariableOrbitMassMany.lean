module

public import Proofs.Beal.VariableOrbitMassSquares
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! # Few integers with many distinct prime divisors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassMany
noncomputable section
open Finset

theorem weight {n : ℕ} (pos : 0<n) : 2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors pos.ne',← prod_const]
  refine prod_le_prod fun p hp => ?_
  have h : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  omega

/-- Count the same pairs of positive integers d, n with d dividing n in the two orders. -/
theorem total (X : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)) ≤ (X:ℝ)*(1+Real.log X) := by
  have eq (n : ℕ) (hn : n ∈ Icc 1 X) :
      n.divisors = {d ∈ Icc 1 X | d ∣ n} := by
    obtain ⟨pos,hi⟩ := mem_Icc.mp hn
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 pos,(Nat.le_of_dvd pos h.1).trans hi⟩,h.1⟩,
      fun h => ⟨h.2,ne_of_gt pos⟩⟩
  calc
    _ = ∑ n ∈ Icc 1 X, (#{d ∈ Icc 1 X | d ∣ n} : ℝ) :=
      sum_congr rfl fun n hn => by rw [eq n hn]
    _ = ∑ d ∈ Icc 1 X, (#{n ∈ Icc 1 X | d ∣ n} : ℝ) := by
      simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rw [sum_comm]
    _ ≤ ∑ d ∈ Icc 1 X, (X:ℝ)*(d:ℝ)⁻¹ := by
      simp_rw [← div_eq_mul_inv]
      exact sum_le_sum fun d hd => VariableOrbitMassSquares.multiples X (mem_Icc.mp hd).1
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log X

theorem sharp (X a : ℕ) :
    (#{n ∈ Icc 1 X | a < n.primeFactors.card} : ℝ) ≤
      (X:ℝ)*(1+Real.log X)/2^(a+1) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^(a+1))).mpr
  let S := {n ∈ Icc 1 X | a < n.primeFactors.card}
  calc
    _ = ∑ _ ∈ S, (2:ℝ)^(a+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, (n.divisors.card:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨m,large⟩ := mem_filter.mp hn
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) large).trans (weight (mem_Icc.mp m).1)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (total X)

theorem bound {X : ℕ} (pos : 0<X) (a : ℕ) :
    (#{n ∈ Icc 1 X | a < n.primeFactors.card} : ℝ) ≤ (X:ℝ)*(1+Real.log X)/2^a := by
  have log := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast pos)
  exact (sharp X a).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ a)))

#print axioms weight
#print axioms total
#print axioms sharp
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassMany
