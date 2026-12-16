module

public import Proofs.Beal.VariableOrbitRankCriterion
import Mathlib.Tactic

/-! # The quadratic generators and the integral tame trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMBasis
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range z z_primitive xi xi_primitive)
open VariableOrbitRankInvolutions (τ τ_z τ_xi θ_xi)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

local notation "L" => F E h
local notation "B₀" => D E h
local notation "ι" => algebraMap (𝓞 L) (𝓞 E)
local notation "φ" => algebraMap (𝓞 B₀) (𝓞 L)

def zF : L := ⟨z E h,(VariableOrbitRankSubfield.mem_fixed E h _).mpr (τ_z E h)⟩

theorem primitive : IsPrimitiveRoot (zF E h) p :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp (z_primitive E h)

theorem action : θ₀ E h (zF E h) = (zF E h)⁻¹ :=
  Subtype.ext (VariableAwayFields.j_z E h (z_primitive E h).pow_eq_one)

abbrev Z : 𝓞 L := (primitive E h).toInteger
abbrev X : 𝓞 E := (xi_primitive E h).toInteger

theorem generator :
    Algebra.adjoin ℤ {ι (Z E h) * X E h} = ⊤ := by
  have hit := VariableAwayFields.product_primitive E h (z_primitive E h) (xi_primitive E h)
  have full := hit.integralPowerBasis.adjoin_gen_eq_top
  rw [hit.integralPowerBasis_gen] at full
  have eq : ι (Z E h) * X E h = hit.toInteger := by
    apply Subtype.ext
    rfl
  rwa [eq]

theorem tame_trace :
    ∃ a : 𝓞 B₀, ι (φ a) * X E h = (X E h)^2+1 := by
  let u := xi E h
  have ht : τ E h (u+u⁻¹) = u+u⁻¹ := by
    dsimp only [u]
    rw [map_add,map_inv₀,τ_xi,inv_inv,add_comm]
  let y : L := ⟨u+u⁻¹,(VariableOrbitRankSubfield.mem_fixed E h _).mpr ht⟩
  have hj : θ₀ E h y=y := by
    apply Subtype.ext
    change VariableAwayFields.j E h (xi E h+(xi E h)⁻¹)=_
    rw [map_add,map_inv₀,θ_xi]
  have mem : y ∈ VariableOrbitRankCriterion.realField E h := by
    rw [VariableOrbitRankCriterion.realField,IntermediateField.mem_fixedField_iff,
      Subgroup.forall_mem_zpowers]
    exact (MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy
      (g:=(θ₀ E h).toRatAlgEquiv)).mpr hj
  let b : B₀ := ⟨y,mem⟩
  have hi : IsIntegral ℤ b := by
    apply (isIntegral_algebraMap_iff (B:=L)).mp
    apply (isIntegral_algebraMap_iff (B:=E)).mp
    exact ((xi_primitive E h).isIntegral hq.out.pos).add
      ((xi_primitive E h).inv.isIntegral hq.out.pos)
  refine ⟨⟨b,hi⟩,?_⟩
  apply Subtype.ext
  change (u+u⁻¹)*u=u^2+1
  rw [add_mul,inv_mul_cancel₀ ((xi_primitive E h).ne_zero hq.out.ne_zero),sq]

#print axioms primitive
#print axioms action
#print axioms generator
#print axioms tame_trace

end
end Proofs.Beal.VariableOrbitCMBasis
