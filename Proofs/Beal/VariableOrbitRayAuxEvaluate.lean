module

public import Proofs.Beal.VariableOrbitRayUnitDual
import Mathlib.Tactic

/-! # Evaluate period ratios at a split prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxEvaluate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Polynomial VariableRealFactor VariableUnits
open VariableOrbitRayUnitEquation (index)
open VariableOrbitRayFourier (phase primitive)
variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    {t : ZMod ℓ} (ht : IsPrimitiveRoot t p)

def d (t : ZMod ℓ) (a : ZMod p) : ZMod ℓ :=
  2-(phase t a+(phase t a)^(p-1))

set_option backward.isDefEq.respectTransparency false in
def reduce [NeZero (p:ZMod ℓ)] (ht : IsPrimitiveRoot t p) : 𝓞 K →ₐ[ℤ] ZMod ℓ :=
  hz.integralPowerBasis.lift t (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact ht.isRoot_cyclotomic hp.out.pos)

include hz ht in
omit [IsCMField K] in
theorem generator [NeZero (p:ZMod ℓ)] :
    reduce hz ht hz.toInteger=t := by
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

include hz in
omit [IsCyclotomicExtension {p} ℚ K] in
theorem period : embed K (delta hz) = 2-(hz.toInteger+hz.toInteger^(p-1)) := by
  have inv : z^(p-1) = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le,hz.pow_eq_one]
  apply RingOfIntegers.ext
  change algebraMap (O K) K (delta hz) = 2-(z+z^(p-1))
  rw [map_delta,inv]

include ht in
theorem index_pow (a : ZMod p) (i : J p) :
    d t (a*index i) =
    2-((phase t a)^(i.val+2)+((phase t a)^(p-1))^(i.val+2)) := by
  have pow : phase t (a*index i) = phase t a ^ (i.val+2) := by
    rw [VariableOrbitRayFourier.mul ht.pow_eq_one,index,phase,
      ZMod.val_natCast_of_lt (by have := i.isLt;omega)]
  rw [d,pow,←pow_mul,←pow_mul,mul_comm (i.val+2)]

#print axioms generator
#print axioms period
#print axioms index_pow

end
end Proofs.Beal.VariableOrbitRayAuxEvaluate
