module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Uniform bounds for the squarefree divisor count and the totient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseDivisors
open Finset Filter

/-- Every prime factor at least 128 pays for seven factors of two. -/
theorem seventh {n : ℕ} (pos : 0 < n) :
    (2^n.primeFactors.card)^7 ≤ (2^128)^7 * n := by
  let S := n.primeFactors.filter (· < 128)
  let T := n.primeFactors.filter (fun p => ¬p < 128)
  have split : S.card + T.card = n.primeFactors.card :=
    card_filter_add_card_filter_not (· < 128)
  have small : S.card ≤ 128 :=
    (card_le_card (show S ⊆ range 128 from fun _ h =>
      mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have large : (2^T.card)^7 ≤ n := calc
    _ = ∏ _ ∈ T, 128 := by rw [prod_const, ← pow_mul, mul_comm, pow_mul, show (2:ℕ)^7 = 128 by decide]
    _ ≤ ∏ p ∈ T, p := prod_le_prod fun _ h => le_of_not_gt (mem_filter.mp h).2
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun _ h _ => Nat.pos_of_mem_primeFactors h)
    _ ≤ n := Nat.le_of_dvd pos n.prod_primeFactors_dvd
  rw [← split, pow_add, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _) large

theorem bound : ∀ᶠ n : ℕ in atTop, 1024^3 * (2^n.primeFactors.card)^6 < n := by
  let C : ℕ := (2^128)^7
  filter_upwards [eventually_gt_atTop ((1024^3)^7 * C^6)] with n hn
  have pos : 0 < n := Nat.zero_lt_of_lt hn
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 7 ≠ 0)).mp
  calc
    _ = (1024^3)^7 * ((2^n.primeFactors.card)^7)^6 := by
      rw [mul_pow, ← pow_mul _ 6 7, ← pow_mul _ 7 6, mul_comm 6 7]
    _ ≤ (1024^3)^7 * (C*n)^6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (seventh pos) _)
    _ = ((1024^3)^7*C^6)*n^6 := by rw [mul_pow C, mul_assoc]
    _ < n*n^6 := Nat.mul_lt_mul_of_pos_right hn (pow_pos pos _)
    _ = n^7 := (pow_succ' n 6).symm

theorem totient {n : ℕ} (_pos : 0 < n) : n ≤ n.totient * 2^n.primeFactors.card := by
  have denom : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    apply prod_pos
    intro p hp
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  apply Nat.le_of_mul_le_mul_right _ denom
  rw [← Nat.totient_mul_prod_primeFactors n, mul_assoc, ← prod_const, ← prod_mul_distrib]
  refine Nat.mul_le_mul_left _ (prod_le_prod fun p h => ?_)
  have := (Nat.prime_of_mem_primeFactors h).two_le
  omega

theorem exact_sum {n : ℕ} (pos : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d).natAbs = 2^n.primeFactors.card := by
  have point (d : ℕ) : (ArithmeticFunction.moebius d).natAbs =
      if Squarefree d then 1 else 0 := by
    by_cases sq : Squarefree d <;> simp [sq]
  simp_rw [point]
  rw [← sum_filter, Nat.sum_divisors_filter_squarefree pos.ne', Nat.factors_eq]
  simp

theorem small {n : ℕ} (pos : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d).natAbs ≤ 2^n.primeFactors.card :=
  (exact_sum pos).le

#print axioms bound
#print axioms totient
#print axioms exact_sum
#print axioms small
end Proofs.Beal.VariableOrbitReverseDivisors
