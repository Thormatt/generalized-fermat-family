module

public import Proofs.Beal.VariableOrbitCMSelection
public import Proofs.Beal.VariableOrbitCMField
import Mathlib.Tactic

/-! # The first restriction kernel in CRT coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFirstKernel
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

theorem conjugate : (e).symm (-1) = (conjugation E h).toRatAlgEquiv := by
  let u := IsCyclotomicExtension.zeta (p*q) ℚ E
  have hu := IsCyclotomicExtension.zeta_spec (p*q) ℚ E
  let σ := (e).symm (-1)
  have hs : σ u = u⁻¹ := by
    rw [galEquivZMod_apply_of_pow_eq (p*q) E σ hu.pow_eq_one]
    change u^((e ((e).symm (-1)) : G) : ZMod (p*q)).val = _
    rw [MulEquiv.apply_symm_apply]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,hu.pow_eq_one_iff_dvd]
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    exact neg_add_cancel _
  have eq := (hu.powerBasis ℚ).algHom_ext (f := σ.toAlgHom)
    (g := (conjugation E h).toRatAlgEquiv.toAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]
        exact hs.trans (VariableOrbitRankInvolutions.conjugate E h hu.pow_eq_one).symm)
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun eq x)

theorem image : e ((τ E h).toRatAlgEquiv) = -exponent h := by
  apply (e).symm.injective
  rw [MulEquiv.symm_apply_apply, ← mul_neg_one, map_mul, conjugate E h]
  rfl

variable [IsGalois ℚ (F E h)]

abbrev restriction :=
  (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (F E h)).comp (e).symm.toMonoidHom

abbrev kerF := (restriction E h).ker

theorem first : kerF E h = Subgroup.zpowers (-exponent h) := by
  change Subgroup.comap (e).symm.toMonoidHom
    (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (F E h)).ker = _
  refine (Subgroup.map_equiv_eq_comap_symm e
    (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (F E h)).ker).symm.trans ?_
  have k : (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=E) (F E h)).ker =
      Subgroup.zpowers (τ E h).toRatAlgEquiv :=
    (IntermediateField.restrictNormalHom_ker (VariableOrbitRankSubfield.fixedField E h)).trans
      (IntermediateField.fixingSubgroup_fixedField _)
  refine (congrArg (Subgroup.map (e).toMonoidHom) k).trans ?_
  rw [MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers (image E h)

#print axioms conjugate
#print axioms image
#print axioms first

end
end Proofs.Beal.VariableOrbitCMFirstKernel
