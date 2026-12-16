module

public import Proofs.Beal.VariableOrbitMassSquare
public import Proofs.Beal.VariableOrbitMassOverlap
public import Proofs.Beal.VariableOrbitMassExponent
import Mathlib.Tactic

/-! # A lower bound for the exponent of the unit group of a typical modulus -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassTypical

open Finset
variable {n a : ℕ} [NeZero n]

theorem bound (few : n.primeFactors.card ≤ a)
    (square : ∀ m : ℕ, m^2 ∣ n → m ≤ 2^a)
    (pairs : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
      Nat.gcd (r-1) (s-1) ≤ 2^a) :
    n ≤ 2^(a^3+3*a) * Monoid.exponent (ZMod n)ˣ := by
  have rad : (∏ r ∈ n.primeFactors, r) ≤ 2^a * ∏ r ∈ n.primeFactors, (r-1) := calc
    _ ≤ ∏ r ∈ n.primeFactors, 2*(r-1) := by
      refine prod_le_prod fun r hr => ?_
      have := (Nat.prime_of_mem_primeFactors hr).two_le
      omega
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) few)
  have tot : (∏ r ∈ n.primeFactors, (r-1)) ≤
      (2^a)^(a*a) * Monoid.exponent (ZMod n)ˣ := by
    have pos (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < r-1 :=
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hr).one_lt
    exact (VariableOrbitMassOverlap.bound (f:=fun r => r-1) few (by positivity) pos pairs).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ few))
        VariableOrbitMassExponent.bound)
  calc
    _ ≤ (∏ r ∈ n.primeFactors, r) * (2^a)^2 :=
      VariableOrbitMassSquare.bound (NeZero.pos n) square
    _ ≤ (2^a * ((2^a)^(a*a) * Monoid.exponent (ZMod n)ˣ)) * (2^a)^2 :=
      Nat.mul_le_mul_right _ (rad.trans (Nat.mul_le_mul_left _ tot))
    _ = 2^(a + a*(a*a) + a*2) * Monoid.exponent (ZMod n)ˣ := by
      rw [pow_add,pow_add,←pow_mul,←pow_mul]
      ring
    _ = _ := by rw [show a+a*(a*a)+a*2=a^3+3*a by ring]

#print axioms bound

end Proofs.Beal.VariableOrbitMassTypical
