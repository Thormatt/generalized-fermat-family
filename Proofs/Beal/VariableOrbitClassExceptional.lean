module

public import Proofs.Beal.VariableOrbitClassSummable
import Mathlib.Tactic

/-! # Removing finitely many additional rational primes from the degree-one sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassExceptional

open NumberField Ideal VariableOrbitClassFibers VariableOrbitClassSummable

variable (K : Type*) [Field K] [NumberField K]

def bad (p : ℕ) : Set (Spec K) :=
  {P | ¬((absNorm P.asIdeal).Prime ∧ absNorm P.asIdeal ≠ p)}

/-- The exceptional set may include all primes of higher degree, and any finite
set of rational primes may also be discarded in degree one. -/
theorem summable_of_finite (S : Finset ℕ) (A : Set (Spec K))
    (hA : ∀ P ∈ A, (absNorm P.asIdeal).Prime → absNorm P.asIdeal ∈ S) :
    Summable (fun P : A => (absNorm P.val.asIdeal : ℝ)⁻¹) := by
  let f : ℕ → ℝ := fun n => if n ∈ S then 1 else 0
  have nn (n : ℕ) : 0 ≤ f n := by by_cases h : n ∈ S <;> simp [f,h]
  have sf : Summable f := summable_of_ne_finset_zero (s := S) fun n hn => by simp [f,hn]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((square K).add (pull K nn sf)).subtype (fun P => P ∈ A))
  intro P
  change _ ≤ ((rational P.val : ℝ)^2)⁻¹ + f (rational P.val)
  by_cases h : (absNorm P.val.asIdeal).Prime
  · have mem : rational P.val ∈ S := by
      rw [rational_of_prime P.val h]
      exact hA _ P.property h
    rw [show f (rational P.val) = 1 by simp [f,mem]]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast h.one_le)).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (inverse_le K _ h).trans (le_add_of_nonneg_right (nn _))

theorem summable (p : ℕ) [Fact p.Prime] :
    Summable (fun P : bad K p => (absNorm P.val.asIdeal : ℝ)⁻¹) := by
  refine summable_of_finite K {p} (bad K p) ?_
  intro P hP h
  exact Finset.mem_singleton.mpr (of_not_not fun ne => hP ⟨h, ne⟩)

#print axioms summable

end Proofs.Beal.VariableOrbitClassExceptional
