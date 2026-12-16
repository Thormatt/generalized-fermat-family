module

public import Proofs.Beal.VariableOrbitRankFrob
public import Proofs.Beal.VariableOrbitArtinClass
public import Proofs.Beal.VariableOrbitRayOneRadical
import Mathlib.Tactic

/-! # Arithmetic Frobenius on an arbitrary radical root

The multiplier lies in the base field, so the equality can be tested in
any finite Galois extension containing a root. Only the radical line is
assumed unramified. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankMultiplier
noncomputable section
open NumberField IsDedekindDomain Polynomial VariableCover
open VariableOrbitMotionSign (rad irred)
open VariableExclusion (powerClass)
open VariableOrbitRayOneRadical (root root_pow roots)
open VariableOrbitClassCount (prime)
open scoped IsMulCommutative
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime] {E : Type} [Field E]
    {ξ : E} (hz : IsPrimitiveRoot ξ q) {x : Eˣ} (live : powerClass q x ≠ 1)

section Field
variable {L F : Type} [Field L] [Field F] [Algebra E L] [Algebra E F]
    [IsSplittingField E L (rad q x)]

include hz live in
/-- An embedding realizing a prescribed ambient root. -/
theorem embed (L : Type) [Field L] [Algebra E L] [IsSplittingField E L (rad q x)]
    {y : F} (hy : y^q = algebraMap E F (x:E)) :
    ∃ j : L →ₐ[E] F, j (root q x L) = y := by
  let e := adjoinRootXPowSubCEquiv (roots hz) (irred x live) (root_pow (x:=x) L)
  let f := AdjoinRoot.liftAlgHom (rad q x) (Algebra.ofId E F) y (by simp [rad,hy])
  refine ⟨f.comp e.symm.toAlgHom,?_⟩
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
  change f ((adjoinRootXPowSubCEquiv _ _ _).symm _) = _
  rw [adjoinRootXPowSubCEquiv_symm_eq_root]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

def multiplier (hz : IsPrimitiveRoot ξ q) (live : powerClass q x ≠ 1)
    (L : Type) [Field L] [Algebra E L] [IsSplittingField E L (rad q x)] :
    Gal(L/E) ≃* rootsOfUnity q E :=
  autEquivRootsOfUnity (roots hz) (irred x live) L

theorem action (σ : Gal(L/E)) :
    σ (root q x L) = algebraMap E L ((multiplier hz live L σ).val : E) * root q x L := by
  have h := autEquivRootsOfUnity_apply_rootOfSplit (roots hz) (irred x live) L σ
  rw [Subgroup.smul_def,Units.smul_def,Algebra.smul_def] at h
  exact h

end Field

variable [NumberField E]
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "Cl" => ClassGroup (𝓞 E)

/-- A simultaneous specification, independent of the field in which
the chosen roots of different radicals are compared. -/
def Pairs (q : ℕ) (x : Eˣ) (χ : Cl →* rootsOfUnity q E) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [Algebra E F] [FiniteDimensional E F] [IsGalois E F]
    (P : PE) (Q : HeightOneSpectrum (𝓞 F)), Q.asIdeal.LiesOver P.asIdeal →
    ∀ y : F, y^q = algebraMap E F (x:E) →
      arithFrobAt (S:=𝓞 F) (𝓞 E) Gal(F/E) Q.asIdeal y =
        algebraMap E F ((χ (ClassGroup.mk0 (prime P))).val : E) * y

include hz in
theorem trivial (unit : powerClass q x = 1) : Pairs q x 1 := by
  intro F _ _ _ _ _ P Q _ y hy
  obtain ⟨u,hu⟩ := (VariableDetection.trivial_iff q x).mp unit
  rw [hu,map_pow] at hy
  obtain ⟨n,rfl⟩ := VariableOrbitRayOneRadical.ratio
    (hz.map_of_injective (algebraMap E F).injective) hy
  simp only [map_mul,map_pow,AlgEquiv.commutes,MonoidHom.one_apply,
    OneMemClass.coe_one,Units.val_one,map_one,one_mul]

variable {L : Type} [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L]
    [IsAbelianGalois E L] [IsSplittingField E L (rad q x)]
local notation "PL" => HeightOneSpectrum (𝓞 L)

theorem pairs (χ : Cl →* Gal(L/E))
    (ur : ∀ P : PL, Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal)
    (ev : ∀ (P : PE) (Q : PL), Q.asIdeal.LiesOver P.asIdeal → χ (ClassGroup.mk0 (prime P)) =
      arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) Q.asIdeal) :
    Pairs q x ((multiplier hz live L).toMonoidHom.comp χ) := by
  intro F _ _ _ _ _ P Q h y hy
  obtain ⟨j,rfl⟩ := embed hz live L hy
  rw [VariableOrbitRankFrob.restrict j Q (root q x L) ur,
    ←ev P _ (VariableOrbitRankFrob.contract_liesOver j Q h),action hz live,map_mul,j.commutes]
  rfl

#print axioms embed
#print axioms action
#print axioms trivial
#print axioms pairs

end
end Proofs.Beal.VariableOrbitRankMultiplier
