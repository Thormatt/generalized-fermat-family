module

public import Proofs.Beal.VariableOrbitMassTypical
import Mathlib.Tactic

/-! # Uniform exponent loss in terms of an external scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassScale

theorem bound {n a t : ℕ} [NeZero n] (few : n.primeFactors.card ≤ a)
    (square : ∀ m : ℕ, m^2 ∣ n → m ≤ 2^a)
    (pairs : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
      Nat.gcd (r-1) (s-1) ≤ 2^a)
    (large : 2^(a^4) ≤ t) (low : 4 ≤ a) :
    n ≤ t * Monoid.exponent (ZMod n)ˣ := by
  have small : a^3 + 3*a ≤ a^4 := calc
    _ ≤ a^3 + 3*a^3 := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) a)) _
    _ = 4*a^3 := by ring
    _ ≤ a*a^3 := Nat.mul_le_mul_right _ low
    _ = a^4 := (pow_succ' _ _).symm
  exact (VariableOrbitMassTypical.bound few square pairs).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) small).trans large))

#print axioms bound

end Proofs.Beal.VariableOrbitMassScale
