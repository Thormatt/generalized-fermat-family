module

public import Proofs.Beal.VariableOrbitMassDivisors
import Mathlib.Tactic

/-! # Uniform divisor counts on every fixed power scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearDivisors
open Filter

theorem power (D : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ n : ℕ,
    n ≤ 2*u^D → n.divisors.card ≤ u := by
  obtain ⟨C,hC⟩ := VariableOrbitMassDivisors.growth (D+1) (by omega)
  filter_upwards [eventually_ge_atTop (C*2)] with u big
  intro n le
  rcases n.eq_zero_or_pos with eq|pos
  · simp [eq]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (Nat.succ_ne_zero D)).mp
  calc
    _ ≤ C*n := hC n pos
    _ ≤ C*(2*u^D) := Nat.mul_le_mul_left _ le
    _ = C*2*u^D := (Nat.mul_assoc ..).symm
    _ ≤ u*u^D := Nat.mul_le_mul_right _ big
    _ = _ := (pow_succ' _ _).symm

theorem small (K : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ t : ℕ, t ≤ u^(2*K) →
    ∀ n : ℕ, n ≤ 2*t^64 → n.divisors.card ≤ u := by
  filter_upwards [power (128*K)] with u h
  intro t size n le
  apply h n
  calc
    _ ≤ 2*t^64 := le
    _ ≤ 2*(u^(2*K))^64 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)
    _ = 2*u^(128*K) := by rw [← pow_mul,show 2*K*64=128*K by ring]

#print axioms power
#print axioms small

end Proofs.Beal.VariableOrbitNearDivisors
