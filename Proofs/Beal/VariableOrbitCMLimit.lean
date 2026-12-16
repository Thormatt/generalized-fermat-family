module

public import Proofs.Beal.VariableOrbitCMZeta
import all Proofs.Beal.VariableOrbitZeta
import Mathlib.Tactic

/-! # Identifying the residue of a product containing the trivial character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMLimit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Ideal NumberField UniqueFactorizationMonoid Finset DirichletCharacter
open SeventeenIdealCount
open scoped Classical Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048


open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMIdealCount (degree primesAbove localCoefficient prime_power_count degree_pos)
variable {N : ℕ} [NeZero N]
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (S : Finset (Character N))

open Filter Set
open VariableOrbitCMZeta (Factors zeta_factorization)
open VariableOrbitZeta (trivial_factor nontrivial_continuous)
variable (loc : Factors K S) (one : (1:Character N) ∈ S)

def regularPart (S : Finset (Character N)) (s : ℂ) : ℂ :=
  ∏ χ ∈ S.erase (1 : Character N), primitiveL χ s

include loc one
/-- The pole comes entirely from the unique conductor-one factor. -/
theorem residue_product : (dedekindZeta_residue K : ℂ) = (regularPart S) 1 := by
  have real_limit : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have above : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have punctured : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨real_limit, above.mono ?_⟩
    intro s hs
    simpa using hs.ne'
  have regular : ContinuousAt (regularPart S) 1 :=
    tendsto_finsetProd _ fun χ h => nontrivial_continuous χ (mem_erase.mp h).1
  have limit := (riemannZeta_residue_one.comp punctured).mul (regular.tendsto.comp real_limit)
  apply tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [←one_mul ((regularPart S) 1)]
  refine limit.congr' (above.mono ?_)
  intro s hs
  change ((s:ℂ)-1) * riemannZeta s * (regularPart S) s =
    ((s:ℂ)-1) * dedekindZeta K s
  rw [zeta_factorization K S loc (by simpa using hs), mul_assoc]
  change _ = _ * ∏ χ ∈ S, primitiveL χ s
  rw [←mul_prod_erase S (fun χ : Character N => primitiveL χ s) one, trivial_factor]
  rfl


theorem residue_magnitude : dedekindZeta_residue K =
    ∏ χ ∈ S.erase (1 : Character N), ‖primitiveL χ 1‖ := by
  have eq := congrArg norm (residue_product K S loc one)
  simpa [regularPart, norm_prod, Real.norm_eq_abs,
    abs_of_pos (dedekindZeta_residue_pos K)] using eq



#print axioms residue_product
#print axioms residue_magnitude

end
end Proofs.Beal.VariableOrbitCMLimit
