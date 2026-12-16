module

public import Proofs.Beal.VariableOrbitJacobiInterface
import Mathlib.Tactic

/-! # Testing a class group homomorphism on the support of a fractional ideal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiIdeal
open NumberField FractionalIdeal IsDedekindDomain
open VariableQuotient (FI)
open VariableOrbitJacobiInterface (halfProduct)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable (K : Type*) [Field K] [NumberField K]

/-- Negative valuations are retained when passing from prime ideals to classes. -/
theorem on_support {G : Type*} [CommGroup G] (φ : ClassGroup (𝓞 K) →* G)
    (I : (FI K)ˣ) (hyp : ∀ P : HeightOneSpectrum (𝓞 K), count K P (I:FI K) ≠ 0 →
      φ (ClassGroup.mk0 ⟨P.asIdeal,mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)=1) :
    φ (ClassGroup.mk K I)=1 := by
  classical
  let e (P : HeightOneSpectrum (𝓞 K)) := count K P (I:FI K)
  let prime (P : HeightOneSpectrum (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
    ⟨P.asIdeal,mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have finite : {P | e P ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I:FI K))
  let s := finite.toFinset
  have fac : I = ∏ P ∈ s, (FractionalIdeal.mk0 K (prime P))^(e P) := by
    apply Units.ext
    change (I:FI K) = Units.coeHom (FI K) (∏ P ∈ s, (FractionalIdeal.mk0 K (prime P))^(e P))
    rw [map_prod]
    simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,FractionalIdeal.coe_mk0,prime]
    exact (finprod_heightOneSpectrum_factorization' K (Units.ne_zero I)).symm.trans
      (finprod_eq_prod_of_mulSupport_subset _ (by
        intro P hP
        apply finite.mem_toFinset.mpr
        intro zero
        exact hP (by simp [show count K P (I:FI K)=0 from zero])))
  rw [fac,map_prod,map_prod]
  refine Finset.prod_eq_one fun P hP => ?_
  rw [map_zpow,ClassGroup.mk_mk0,map_zpow,hyp P (finite.mem_toFinset.mp hP),one_zpow]

theorem lift (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] (I : (FI K)ˣ)
    (hyp : ∀ P : HeightOneSpectrum (𝓞 K), count K P (I:FI K) ≠ 0 →
      halfProduct K p (ClassGroup.mk0 ⟨P.asIdeal,mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)=1) :
    halfProduct K p (ClassGroup.mk K I)=1 :=
  on_support K (halfProduct K p) I hyp

#print axioms on_support
#print axioms lift

end
end Proofs.Beal.VariableOrbitJacobiIdeal
