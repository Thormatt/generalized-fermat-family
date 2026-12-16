module

public import Proofs.Beal.VariableOrbitJacobiSplit
import Mathlib.Tactic

/-! # Cyclotomic evaluation in the prime field with the prescribed kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiResidue
open NumberField IsDedekindDomain Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p l : ℕ} [hp : Fact p.Prime] [Fact l.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) {u : ZMod l}

set_option backward.isDefEq.respectTransparency false in
theorem evaluate (hu : IsPrimitiveRoot u p) :
    ∃ φ : 𝓞 K →+* ZMod l, φ hz.toInteger = u := by
  let f : 𝓞 K →ₐ[ℤ] ZMod l := hz.integralPowerBasis.lift u (by
    rw [IsPrimitiveRoot.integralPowerBasis_gen,←minpoly.algebraMap_eq
      (show Function.Injective (algebraMap (𝓞 K) K) from RingOfIntegers.coe_injective)]
    change aeval _ (minpoly ℤ z) = 0
    rw [←show cyclotomic p ℤ = minpoly ℤ z from cyclotomic_eq_minpoly hz hp.out.pos,
      aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    have h := congrArg (eval u) (cyclotomic_prime_mul_X_sub_one (ZMod l) p)
    rw [eval_mul,eval_sub,eval_sub,eval_pow,eval_X,eval_one,hu.pow_eq_one,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hu.ne_one hp.out.one_lt)))
  refine ⟨f.toRingHom,?_⟩
  rw [←hz.integralPowerBasis_gen]
  exact PowerBasis.lift_gen ..

theorem agree {R : Type*} [CommRing R] (f g : 𝓞 K →+* R)
    (eq : f hz.toInteger = g hz.toInteger) : f=g := by
  have h := hz.integralPowerBasis.algHom_ext
    (f:=f.toIntAlgHom) (g:=g.toIntAlgHom) (by simpa using eq)
  exact congrArg AlgHom.toRingHom h

theorem kernel (P : HeightOneSpectrum (𝓞 K)) (ι : ZMod l →+* (𝓞 K ⧸ P.asIdeal))
    (he : ι u=Ideal.Quotient.mk P.asIdeal hz.toInteger)
    (φ : 𝓞 K →+* ZMod l) (hφ : φ hz.toInteger=u) :
    ∀ x, x ∈ P.asIdeal ↔ φ x=0 := by
  have same := agree hz (ι.comp φ) (Ideal.Quotient.mk P.asIdeal)
    (by rw [RingHom.comp_apply,hφ,he])
  intro x
  rw [←Ideal.Quotient.eq_zero_iff_mem,←same,RingHom.comp_apply]
  exact map_eq_zero_iff _ ι.injective

#print axioms evaluate
#print axioms agree
#print axioms kernel
end
end Proofs.Beal.VariableOrbitJacobiResidue
