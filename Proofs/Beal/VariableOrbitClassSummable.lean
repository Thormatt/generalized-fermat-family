module

public import Proofs.Beal.VariableOrbitClassFibers
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Pulling a nonnegative summable series back along rational prime fibres -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassSummable

open NumberField Ideal VariableOrbitClassFibers

variable (K : Type*) [Field K] [NumberField K]

theorem pull {f : ℕ → ℝ} (nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable (fun P : Spec K => f (rational P)) := by
  refine summable_of_sum_le (c := (Module.finrank ℚ K : ℝ) * ∑' n, f n)
    (fun P => nn (rational P)) ?_
  intro s
  rw [Finset.sum_comp f rational]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (s.image rational) fun n _ => nn n) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card s n)) (nn n)

/-- A convergent majorant for the inverse norms at all higher-degree primes. -/
theorem square :
    Summable (fun P : Spec K => ((rational P : ℝ)^2)⁻¹) :=
  pull K (f := fun n => ((n : ℝ)^2)⁻¹) (fun _ => by positivity)
    (Real.summable_nat_pow_inv.mpr (by decide))

theorem inverse_le (P : Spec K) (h : ¬(absNorm P.asIdeal).Prime) :
    (absNorm P.asIdeal : ℝ)⁻¹ ≤ ((rational P : ℝ)^2)⁻¹ := by
  have hp := (rational_prime P).pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast square_le P h)

theorem higher :
    Summable (fun P : {P : Spec K // ¬(absNorm P.asIdeal).Prime} =>
      (absNorm P.val.asIdeal : ℝ)⁻¹) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun P => inverse_le K P.val P.property) ((square K).subtype _)

#print axioms higher

end Proofs.Beal.VariableOrbitClassSummable
