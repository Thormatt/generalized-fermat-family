module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! # An elementary uniform fourth-power bound for the divisor count -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeDivisors
open Finset

private theorem factor (p k : ℕ) (hp : 2 ≤ p) :
    (k+1)^4 ≤ (if p < 16 then 256 else 1) * p^k := by
  split
  · have le : k+1 ≤ 4 * 2^(k/4) := by
      have := Nat.lt_two_pow_self (n := k/4)
      omega
    calc
      _ ≤ (4 * 2^(k/4))^4 := Nat.pow_le_pow_left le 4
      _ = 256 * 2^(k/4*4) := by rw [mul_pow, pow_mul, show 4^4=256 by decide]
      _ ≤ 256 * p^k := by
        refine Nat.mul_le_mul_left _ ?_
        exact (Nat.pow_le_pow_right (by decide) (by omega : k/4*4 ≤ k)).trans
          (Nat.pow_le_pow_left hp _)
  next big =>
    rw [one_mul]
    refine (Nat.pow_le_pow_left (show k+1 ≤ 2^k from Nat.lt_two_pow_self) 4).trans ?_
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (show 16 ≤ p from le_of_not_gt big) _

/-- Only primes below 16 need a constant in the local estimate. -/
theorem fourth {n : ℕ} (pos : 0 < n) : n.divisors.card^4 ≤ 256^16 * n := by
  have few : (n.primeFactors.filter (· < 16)).card ≤ 16 :=
    (card_le_card (show n.primeFactors.filter (· < 16) ⊆ range 16 from fun _ h =>
      mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  rw [Nat.card_divisors pos.ne', ← prod_pow]
  refine (prod_le_prod (fun p hp =>
    factor p (n.factorization p) (Nat.prime_of_mem_primeFactors hp).two_le)).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const, ← Nat.prod_primeFactors_pow_factorization pos.ne']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) few)

/-- This range contains the nonzero translated products used in the collision count. -/
theorem translated {n t : ℕ} (large : 4 * 256^16 ≤ t) (pos : 0 < n)
    (le : n ≤ (2*t^64)^2) : n.divisors.card ≤ t^33 := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
  calc
    _ ≤ 256^16 * n := fourth pos
    _ ≤ 256^16 * (2*t^64)^2 := Nat.mul_le_mul_left _ le
    _ = (4*256^16)*t^128 := by ring
    _ ≤ t^4 * t^128 := Nat.mul_le_mul_right _ (large.trans (Nat.le_self_pow (by decide) _))
    _ = (t^33)^4 := by rw [←pow_add, ←pow_mul]

#print axioms fourth
#print axioms translated
end Proofs.Beal.VariableOrbitBridgeDivisors
