module

public import Proofs.Beal.VariableOrbitMassBudget
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! # Counting prime factors whose squares reach a common threshold -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneBudget

open Finset
variable {d a B X : ℕ} {z : ℤ}

/-- The least integer with square at least X gives a common lower bound on
the primes. Its factor of two in the height exponent is absorbed by the
character order 2d in the lower bound for each multiplicity. -/
theorem count (S : Finset ℕ) (e : ℕ → ℕ) (pos : 0<d) (base : 1<X) (nz : z≠0)
    (cap : z.natAbs ≤ X^(a*d))
    (fail : ∀ q ∈ S, q.Prime ∧ X ≤ q^2 ∧ (q:ℤ)^e q ∣ z)
    (cost : ∀ q ∈ S, 2*d ≤ B*e q) : S.card ≤ B*a := by
  let L := (X-1).sqrt + 1
  have large : 1 < L := Nat.succ_lt_succ (Nat.le_sqrt'.mpr (by simpa using
    (show 1 ≤ X-1 by omega)))
  have sq : X ≤ L^2 := by
    have : X-1 < L^2 := Nat.lt_succ_sqrt' (X-1)
    omega
  refine VariableOrbitMassBudget.count S e (by omega) large nz ?_ ?_ cost
  · calc
      _ ≤ (L^2)^(a*d) := cap.trans (Nat.pow_le_pow_left sq _)
      _ = L^(a*(2*d)) := by rw [←pow_mul,mul_left_comm]
  intro q h
  obtain ⟨pr,le,dv⟩ := fail q h
  exact ⟨pr,Nat.sqrt_lt'.mpr (show X-1 < q^2 by omega),dv⟩

#print axioms count

end Proofs.Beal.VariableOrbitPlaneBudget
