module

public import Proofs.Beal.VariableOrbitCMLimit
public import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Tactic

/-! # Restriction of inertia and a Frobenius congruence to an intermediate field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMRestriction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Ideal
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E] [IsGalois ℚ K] [IsGalois ℚ E]
local notation "r" => AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) K

theorem onto : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective E

omit [IsGalois ℚ E] in
theorem fixed (σ : Gal(E/K)) : σ.restrictScalars ℚ ∈ (r).ker := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap K E).injective
  exact ((σ.restrictScalars ℚ).restrictNormal_commutes K x).trans (σ.commutes x)

theorem invariants : Algebra.IsInvariant (𝓞 K) (𝓞 E) ((r).ker) := by
  let _ := IsGalois.tower_top_of_isGalois ℚ K E
  refine ⟨fun b h => Algebra.IsInvariant.isInvariant (G:=Gal(E/K)) b ?_⟩
  intro σ
  exact h ⟨σ.restrictScalars ℚ,fixed K E σ⟩

omit [IsGalois ℚ E] in
theorem action (σ : Gal(E/ℚ)) (x : 𝓞 K) :
    algebraMap (𝓞 K) (𝓞 E) (r σ • x) = σ • algebraMap (𝓞 K) (𝓞 E) x := by
  apply Subtype.ext
  exact σ.restrictNormal_commutes K x

variable (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 E)) [Q.LiesOver P] [Q.IsPrime]

theorem inertia :
    (Q.inertia Gal(E/ℚ)).map r = P.inertia Gal(K/ℚ) := by
  let _ := invariants K E
  exact Ideal.map_inertia_of_surjective r (r).ker P Q (onto K E) le_rfl (action K E)

omit [IsGalois ℚ E] [Q.IsPrime] in
theorem restrict_congruence (σ : Gal(E/ℚ)) (p : ℕ)
    (frob : ∀ x : 𝓞 E, σ • x - x^p ∈ Q) :
    ∀ x : 𝓞 K, r σ • x - x^p ∈ P := by
  intro x
  rw [Ideal.over_def Q P,Ideal.mem_under,map_sub,map_pow,action]
  exact frob _

#print axioms invariants
#print axioms inertia
#print axioms restrict_congruence

end
end Proofs.Beal.VariableOrbitCMRestriction
