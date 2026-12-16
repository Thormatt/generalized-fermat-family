module

public import Proofs.Beal.VariableOrbitCMEuler
import Mathlib.Tactic

/-! # Dedekind zeta residue for every Galois subfield of a squarefree cyclotomic field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMAbelian
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Ideal IsCyclotomicExtension.Rat
open VariableOrbitCMFourier (characters)
open VariableOrbitCMEuler (projection)
open VariableOrbitZeta (primitiveL)
open scoped Classical
set_option maxHeartbeats 2500000
variable {N : ℕ} [NeZero N] (K E : Type) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsScalarTower ℚ K E]
    [IsGalois ℚ K] [IsCyclotomicExtension {N} ℚ E]

theorem factors (sq : Squarefree N) :
    VariableOrbitCMZeta.Factors K (characters (projection K E N).ker) := by
  intro p hp T
  by_cases h : p ∣ N
  · obtain ⟨m,hm⟩ := h
    let _ : NeZero m := ⟨fun em => NeZero.ne N (by rw [hm,em,mul_zero])⟩
    exact VariableOrbitCMEuler.local_factor K E p (show m∣N by rw [hm]; exact dvd_mul_left _ _)
      (.inr hm) (Nat.coprime_of_squarefree_mul (hm ▸ sq)) T
  exact VariableOrbitCMEuler.local_factor K E p (dvd_refl N) (.inl rfl)
    (hp.out.coprime_iff_not_dvd.mpr h) T

/-- The rational trivial factor has residue one. Every other character is evaluated
at its own conductor, including when the level has extra prime divisors. -/
theorem residue (sq : Squarefree N) :
    dedekindZeta_residue K = ∏ χ ∈ (characters (projection K E N).ker).erase 1,
        ‖primitiveL χ 1‖ :=
  VariableOrbitCMLimit.residue_magnitude K _ (factors K E sq)
    (VariableOrbitCMFourier.trivial _)

#print axioms factors
#print axioms residue

end
end Proofs.Beal.VariableOrbitCMAbelian
