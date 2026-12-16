module

public import Proofs.Beal.VariableOrbitBridgeDegree
import Mathlib.Tactic

/-! # Count prime divisors with a Frobenius multiplicity lower bound -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassBudget
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {t a B L : ℕ} {z : ℤ}

theorem weighted (S : Finset ℕ) (e : ℕ → ℕ) (base : 1 < L) (nz : z≠0)
    (cap : z.natAbs ≤ L^a)
    (fail : ∀ q ∈ S, q.Prime ∧ L ≤ q ∧ (q:ℤ)^e q ∣ z) : ∑ q ∈ S, e q ≤ a := by
  have dv : (∏ q ∈ S, (q:ℤ)^e q) ∣ z := by
    apply Finset.prod_dvd_of_coprime _ (fun q h => (fail q h).2.2)
    intro q h r k ne
    exact (((Nat.coprime_primes (fail q h).1 (fail r k).1).mpr ne).isCoprime.pow_left).pow_right
  have d : (∏ q ∈ S, q^e q) ∣ z.natAbs := by
    rw [← Int.natCast_dvd]
    simpa only [Nat.cast_prod,Nat.cast_pow] using dv
  apply (Nat.pow_le_pow_iff_right base).mp
  rw [←prod_pow_eq_pow_sum]
  exact (prod_le_prod fun q h => Nat.pow_le_pow_left (fail q h).2.1 _).trans
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d).trans cap)

theorem count (S : Finset ℕ) (e : ℕ → ℕ) (pos : 0<t) (base : 1 < L) (nz : z≠0)
    (cap : z.natAbs ≤ L^(a*t))
    (fail : ∀ q ∈ S, q.Prime ∧ L ≤ q ∧ (q:ℤ)^e q ∣ z)
    (cost : ∀ q ∈ S, t ≤ B*e q) : S.card ≤ B*a := by
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc,←smul_eq_mul,←sum_const]
  exact (sum_le_sum cost).trans (by
    rw [←mul_sum]
    exact Nat.mul_le_mul_left _ (weighted S e base nz cap fail))

#print axioms weighted
#print axioms count

end
end Proofs.Beal.VariableOrbitMassBudget
