module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # The entire repeated part is bounded by one square divisor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassSquare

open Finset
variable {n M : ℕ}

theorem extract (hn : 0 < n) :
    ∃ m : ℕ, m^2 ∣ n ∧ n ≤ (∏ r ∈ n.primeFactors, r) * m^2 := by
  let m := ∏ r ∈ n.primeFactors, r^(n.factorization r / 2)
  have e : m^2 = ∏ r ∈ n.primeFactors, r^(n.factorization r / 2 * 2) := by
    simp only [m,prod_pow,pow_mul]
  refine ⟨m,?_,?_⟩
  · rw [e]
    apply dvd_trans _ (Nat.prod_primeFactors_pow_factorization hn.ne').symm.dvd
    exact prod_dvd_prod_of_dvd _ _ fun r _ => pow_dvd_pow _ (by omega)
  · rw [e,←prod_mul_distrib]
    apply (Nat.prod_primeFactors_pow_factorization hn.ne').le.trans
    refine prod_le_prod fun r hr => ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos (by omega)

theorem bound (hn : 0 < n) (square : ∀ m : ℕ, m^2 ∣ n → m ≤ M) :
    n ≤ (∏ r ∈ n.primeFactors, r) * M^2 := by
  obtain ⟨m,dv,h⟩ := extract hn
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (square m dv) 2))

#print axioms extract
#print axioms bound

end Proofs.Beal.VariableOrbitMassSquare
