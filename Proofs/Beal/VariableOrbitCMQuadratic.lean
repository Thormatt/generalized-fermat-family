module

public import Proofs.Beal.VariableOrbitCMIntegral
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic

/-! # Discriminants of monogenic quadratic towers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMQuadratic
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField

open Polynomial

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private theorem basis (deg : Module.finrank K L = 2) (z : L)
    (out : z ∉ (algebraMap K L).range) :
    (minpoly K z).natDegree = 2 ∧ Algebra.adjoin K {z} = ⊤ := by
  have int := IsIntegral.of_finite K z
  have eq : (minpoly K z).natDegree = 2 :=
    le_antisymm ((minpoly.natDegree_le z).trans_eq deg) ((minpoly.two_le_natDegree_iff int).mpr out)
  refine ⟨eq,?_⟩
  apply Subalgebra.toSubmodule_injective
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank K (Algebra.adjoin K {z}) = Module.finrank K L
  rw [(Algebra.adjoin.powerBasis int).finrank,Algebra.adjoin.powerBasis_dim,eq,deg]

private theorem polynomial {x : 𝓞 L} (deg : (minpoly K (x:L)).natDegree = 2)
    (a : 𝓞 K) (tr : algebraMap (𝓞 K) (𝓞 L) a * x = x^2+1) :
    minpoly (𝓞 K) x = X^2 - C a * X + 1 := by
  have int := IsIntegral.of_finite (𝓞 K) x
  change (minpoly K (algebraMap (𝓞 L) L x)).natDegree = 2 at deg
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L int,
    (minpoly.monic int).natDegree_map] at deg
  have aux : X^2 - C a * X + 1 = C 1 * X^2 + C (-a) * X + C 1 := by
    rw [map_neg,map_one]; ring
  have eq : (X^2 - C a * X + 1).natDegree = 2 := by
    rw [aux,natDegree_quadratic one_ne_zero]
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int)
  · rw [Monic.def, ← coeff_natDegree,eq]
    rw [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_one]
    simp
  · apply minpoly.isIntegrallyClosed_dvd int
    simp only [map_add,map_sub,map_pow,map_mul,map_one,aeval_X,aeval_C]
    rw [tr]
    ring
  · rw [eq,deg]

/-- The different has a generator whose product with the given integral
generator is its square minus one. This also identifies its absolute norm. -/
theorem discr_step {x : 𝓞 L}
    (deg : Module.finrank K L = 2) (out : (x:L) ∉ (algebraMap K L).range)
    (gen : Algebra.adjoin (𝓞 K) {x} = ⊤)
    (tr : ∃ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) a * x = x^2+1) :
    ∃ y : 𝓞 L, y*x=x^2-1 ∧
      (discr L).natAbs = (Algebra.norm ℤ y).natAbs * (discr K).natAbs^2 := by
  obtain ⟨a,ha⟩ := tr
  obtain ⟨d,b⟩ := basis K L deg x out
  have poly := polynomial K L (x:=x) d a ha
  have eq := conductor_mul_differentIdeal (𝓞 K) K L x b
  rw [conductor_eq_top_of_adjoin_eq_top gen,Ideal.top_mul,poly] at eq
  refine ⟨aeval x (derivative (X^2 - C a * X + 1)),?_,?_⟩
  · simp
    linear_combination -ha
  · rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
      deg,eq,Ideal.absNorm_span_singleton]

omit [NumberField K] [NumberField L] in
theorem outside {l : ℕ} (big : 2<l) {z : L} (prim : IsPrimitiveRoot z l)
    (σ : L ≃+* L) (fix : ∀ a : K, σ (algebraMap K L a) = algebraMap K L a)
    (inv : σ z=z⁻¹) : z ∉ (algebraMap K L).range := by
  rintro ⟨a,rfl⟩
  exact VariableOrbitCMIntegral.neq_inv big prim ((fix a).symm.trans inv)

#print axioms discr_step
#print axioms outside

end
end Proofs.Beal.VariableOrbitCMQuadratic
