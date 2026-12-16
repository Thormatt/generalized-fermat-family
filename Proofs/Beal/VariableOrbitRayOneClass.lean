module

public import Proofs.Beal.VariableOrbitRayOneDescent
import Mathlib.Tactic

/-! # Elimination of the weight-one ideal class character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneClass

open NumberField VariableClassAction
open VariableAwayFields (xi_primitive z_primitive embed)
open VariableOrbitRayTame (gal)
noncomputable section
set_option maxHeartbeats 1600000

variable {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {G : Type*} [CommGroup G]
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)

include hv in
/-- A character fixed by the tame generator and inverted by the branch
involution factors through the trivial character on extended classes.
In particular no choice of a subextension of the Kummer field is needed. -/
theorem of_inverse {L : ℕ → ℕ}
    (test : VariableOrbitJacobiLinear.Certificate q (-1 : (ZMod p)ˣ) L)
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
  exact VariableOrbitRayOneDual.of_inverse hv h.odd ho.out test ψ (fun _ => exponent _) anti

#print axioms of_inverse

end
end Proofs.Beal.VariableOrbitRayOneClass
