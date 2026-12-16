module

public import Proofs.Beal.VariableOrbitRayOneClass
public import Proofs.Beal.VariableOrbitRayQuotientClass
import Mathlib.Tactic

/-! # Descent of the invariant character to the prime conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDual
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "Cl" => ClassGroup (𝓞 E)
open VariableAwayFields (embed z_primitive xi_primitive)
variable {G : Type*} [CommGroup G]

include hv in
/-- A character fixed by the tame generator and inverted by the branch
involution factors through the trivial character on extended classes.
In particular no choice of a subextension of the Kummer field is needed. -/
theorem trivial (base : VariableQuotient.NoInvertedClasses q B)
    (χ : ClassGroup (𝓞 E) →* G)
    (exponent : ∀ C, χ C ^ q = 1) (fix : ∀ C, χ (action E σ₀ C) = χ C)
    (sign : ∀ C, χ (action E θ C) = (χ C)⁻¹)
    (C : ClassGroup (𝓞 E)) : χ C = 1 := by
  let f := embed E hv (z_primitive E h)
  let _ : Algebra B E := f.toAlgebra
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := IsGalois.tower_top_of_isGalois ℚ B E
  have deg : Module.finrank B E = q-1 := VariableTransfer.degree_eq h.ne.symm
  have eq : ((σ₀).toRingHom.comp f).toRatAlgHom = f.toRatAlgHom := by
    apply (hv.powerBasis ℚ).algHom_ext
    rw [hv.powerBasis_gen ℚ]
    exact VariableOrbitRayTame.fix h gen E (hv.map_of_injective f.injective).pow_eq_one
  let τ : Gal(E/B) := { (gal h E gen).toRingEquiv with commutes' := DFunLike.congr_fun eq }
  have raised := VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one
  refine VariableOrbitRayOneDescent.detect χ (VariableTransfer.degree_coprime (C:=B)
    (E:=E) h.ne.symm) exponent
      (VariableOrbitRayOneDescent.invariant χ deg (xi_primitive E h) gen τ raised fix) ?_ C
  let ψ := χ.comp (ClassGroup.extendedHom (𝓞 B) (𝓞 E))
  have anti (D : ClassGroup (𝓞 B)) : ψ (action B (IsCMField.complexConj B).toRingEquiv D) =
      (ψ D)⁻¹ := by
    simp only [ψ,MonoidHom.comp_apply]
    have compat := VariableAwayFields.restrict E h (algebraMap B E)
    have he := VariableOrbitRayOneExtend.commute (B:=B) (E:=E)
      (IsCMField.complexConj B).toRingEquiv θ compat D
    exact (congrArg χ he).trans (sign _)
  refine VariableOrbitRayOneDual.kill ho.out
    (action B (IsCMField.complexConj B).toRingEquiv) ?_
      (VariableOrbitRayQuotientClass.trivial ho.out base) ψ (fun _ => exponent _) anti
  intro x
  let ι := (IsCMField.complexConj B).toRingEquiv
  have inv : ι*ι=1 := RingEquiv.ext (IsCMField.complexConj_apply_apply B)
  change (action B ι * action B ι) x = x
  rw [←map_mul,inv,map_one]
  rfl

#print axioms trivial

end
end Proofs.Beal.VariableOrbitProjectDual
