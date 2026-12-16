module

public import Proofs.Beal.VariableOrbitBridgeDivisors
public import Proofs.Beal.VariableOrbitBridgeClasses
import Mathlib.Tactic

/-! # Uniform small powers for the divisor function -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset

theorem growth (d : ℕ) (pos : 0 < d) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^d ≤ C*n := by
  have factor (p k : ℕ) (hp : 2 ≤ p) : (k+1)^d ≤ (if p<2^d then d^d else 1)*p^k := by
    split
    · have u : k+1 ≤ d*2^(k/d) := (show k+1 ≤ d*(k/d+1) by
        rw [Nat.mul_add,mul_one]
        have := Nat.mod_add_div k d
        have := Nat.mod_lt k pos
        omega).trans
        (Nat.mul_le_mul_left d (show k/d+1 ≤ 2^(k/d) from Nat.lt_two_pow_self))
      apply (Nat.pow_le_pow_left u d).trans
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k d)).trans
        (Nat.pow_le_pow_left hp _))
    next big =>
      rw [one_mul]
      apply (Nat.pow_le_pow_left (show k+1 ≤ 2^k from Nat.lt_two_pow_self) d).trans
      rw [pow_right_comm]
      exact Nat.pow_le_pow_left (le_of_not_gt big) _
  refine ⟨(d^d)^(2^d),?_⟩
  intro n hn
  have few : (n.primeFactors.filter (· < 2^d)).card ≤ 2^d :=
    (card_le_card (show n.primeFactors.filter (· < 2^d) ⊆ range (2^d) from fun _ h =>
      mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  refine (prod_le_prod (fun p hp =>
    factor p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le)).trans ?_
  rw [prod_mul_distrib,←prod_filter,prod_const,←Nat.prod_primeFactors_pow_factorization hn.ne']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) few)

theorem small : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ 2*t^64 → n.divisors.card ≤ t := by
  obtain ⟨C,hC⟩ := growth 65 (by decide)
  filter_upwards [eventually_ge_atTop (C*2)] with t h
  intro n le
  by_cases nz : n=0
  · simp [nz]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 65≠0)).mp
  calc
    _ ≤ C*n := hC n (Nat.pos_of_ne_zero nz)
    _ ≤ C*(2*t^64) := Nat.mul_le_mul_left _ le
    _ = C*2*t^64 := (Nat.mul_assoc ..).symm
    _ ≤ t*t^64 := Nat.mul_le_mul_right _ h
    _ = t^65 := (pow_succ' _ _).symm

#print axioms growth
#print axioms small

end
end Proofs.Beal.VariableOrbitMassDivisors
