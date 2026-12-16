module

public import Proofs.Beal.VariableOrbitRayAuxEvaluate
public import Proofs.Beal.VariableOrbitRayAuxNormDegree
import Mathlib.Tactic

/-! # Reduction at a chosen primitive root in an arbitrary extension field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxPackedReduction
noncomputable section
open NumberField Polynomial
open VariableRealFactor (O F)
open VariableUnits (embed)
open VariableQuotient (j jO)
open VariableOrbitRayAuxNormOrder (delta)

set_option maxHeartbeats 700000
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z p) {M : Type*} [Field M]
    {u : M} (hu : IsPrimitiveRoot u p)

section Reduce
variable [IsCyclotomicExtension {p} ℚ K]

set_option backward.isDefEq.respectTransparency false in
def reduction (hz : IsPrimitiveRoot z p) (hu : IsPrimitiveRoot u p) : 𝓞 K →ₐ[ℤ] M :=
  hz.integralPowerBasis.lift u (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hu.isRoot_cyclotomic hp.out.pos)

theorem generator :
    reduction hz hu hz.toInteger = u := by
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

theorem coordinate [IsCMField K] :
    reduction hz hu (embed K (VariableRealFactor.delta hz)) = delta u := by
  have inv : u^(p-1) = u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hp.out.one_le,hu.pow_eq_one]
  rw [VariableOrbitRayAuxEvaluate.period,map_sub,map_ofNat,map_add,map_pow,
    generator,inv,delta]
end Reduce

variable [IsCMField K]
theorem fixed (x : O K) : jO K (embed K x) = embed K x := by
  apply RingOfIntegers.ext
  exact IsCMField.complexConj_apply_eq_self K (x:F K)

include hz in
theorem inverse : jO K hz.toInteger * hz.toInteger = 1 := by
  apply RingOfIntegers.ext
  change j K z * z = 1
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have nz : φ z ≠ 0 := (map_ne_zero φ).mpr (hz.ne_zero hp.out.ne_zero)
  apply φ.injective
  rw [map_mul,IsCMField.complexEmbedding_complexConj,map_one]
  have norm := Complex.norm_eq_one_of_pow_eq_one (ζ:=φ z)
    (by rw [←map_pow,hz.pow_eq_one,map_one]) hp.out.ne_zero
  rw [←Complex.inv_eq_conj norm,inv_mul_cancel₀ nz]

variable [IsCyclotomicExtension {p} ℚ K]

theorem image_inverse : reduction hz hu (jO K hz.toInteger) = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  have h := congrArg (reduction hz hu) (inverse hz)
  rwa [map_mul,generator,map_one] at h

#print axioms generator
#print axioms coordinate
#print axioms fixed
#print axioms image_inverse

end
end Proofs.Beal.VariableOrbitRayAuxPackedReduction
