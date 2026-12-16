module

public import Proofs.Beal.VariableOrbitCMFirstKernel
import Mathlib.Tactic

/-! # Restriction through the two quadratic fixed fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMSecondKernel
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open VariableAwayFields
open IsCyclotomicExtension.Rat
open VariableOrbitRankInvolutions (conjugation τ)
open VariableOrbitRankSubfield (F fixedField θ₀)
open VariableOrbitRankCriterion (D realField)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

local notation "G" => (ZMod (p*q))ˣ
local notation "e" => galEquivZMod (p*q) E
open VariableOrbitCMFirstKernel (restriction kerF)
variable [IsGalois ℚ (F E h)]

theorem negative : restriction E h (-1) = (θ₀ E h).toRatAlgEquiv := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (F E h) E).injective
  change _ = algebraMap (F E h) E (θ₀ E h x)
  rw [← VariableOrbitRankSubfield.compat]
  refine (((e).symm (-1)).restrictNormal_commutes (F E h) x).trans ?_
  rw [VariableOrbitCMFirstKernel.conjugate E h]
  change (conjugation E h) _ = _
  rw [← VariableOrbitRankInvolutions.rev]
  change j E h (τ E h _) = _
  rw [VariableOrbitRankSubfield.fixed]

variable [IsGalois ℚ (D E h)]

abbrev kerD :=
  ((AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (D E h)).comp (e).symm.toMonoidHom).ker

theorem transitive :
    (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (D E h)).comp (e).symm.toMonoidHom =
      (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=F E h) (D E h)).comp (restriction E h) := by
  apply MonoidHom.ext
  intro i
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (D E h) E).injective
  let σ := (e).symm i
  let δ := σ.restrictNormal (F E h)
  refine (σ.restrictNormal_commutes (D E h) x).trans ?_
  rw [IsScalarTower.algebraMap_apply (D E h) (F E h) E,
    IsScalarTower.algebraMap_apply (D E h) (F E h) E]
  exact ((σ.restrictNormal_commutes _ _).symm.trans
    (congrArg (algebraMap (F E h) E) (δ.restrictNormal_commutes _ _).symm))

theorem second : kerD E h = kerF E h ⊔ Subgroup.zpowers (-1) := by
  unfold kerD
  rw [transitive]
  change Subgroup.comap (restriction E h)
    (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=F E h) (D E h)).ker = _
  have kd : (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=F E h) (D E h)).ker =
      Subgroup.zpowers (θ₀ E h).toRatAlgEquiv :=
    (IntermediateField.restrictNormalHom_ker (realField E h)).trans
      (IntermediateField.fixingSubgroup_fixedField _)
  rw [kd, ← negative E h, ← MonoidHom.map_zpowers,
    Subgroup.comap_map_eq, sup_comm]

#print axioms negative
#print axioms transitive
#print axioms second

end
end Proofs.Beal.VariableOrbitCMSecondKernel
