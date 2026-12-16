module

public import Proofs.Beal.VariableOrbitJacobiInterface
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Testing the Jacobi class relation by a product of conjugate ideals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiMap
open NumberField IsDedekindDomain
open VariableClassAction (action)
open VariableOrbitJacobiInterface (half halfProduct)
open VariableOrbitRaySlopeCharacter (aut)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K]

/-- The product is indexed by the lower half, with inverse automorphisms. -/
theorem criterion (I : (Ideal (𝓞 K))⁰) :
    halfProduct K p (ClassGroup.mk0 I)=1 ↔
      (∏ i ∈ half p, I.val.map (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom).IsPrincipal := by
  let σ (i : (ZMod p)ˣ) := RingOfIntegers.mapRingEquiv (aut K i⁻¹)
  let J (i : (ZMod p)ˣ) : (Ideal (𝓞 K))⁰ :=
    ⟨I.val.map (σ i).toRingHom, mem_nonZeroDivisors_of_ne_zero (by
      intro h
      exact nonZeroDivisors.ne_zero I.prop
        ((Ideal.map_eq_bot_iff_of_injective (σ i).injective).mp h))⟩
  have eq : halfProduct K p (ClassGroup.mk0 I) = ClassGroup.mk0 (∏ i ∈ half p, J i) := by
    rw [map_prod]
    change (∏ i ∈ half p, action K (aut K i⁻¹) (ClassGroup.mk0 I)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ExceptionalUnramifiedCharacter.action_eq,ClassGroup.mulEquiv_mk0]
    rfl
  rw [eq,ClassGroup.mk0_eq_one_iff (∏ i ∈ half p, J i).property,Submonoid.coe_finsetProd]

theorem prime (P : HeightOneSpectrum (𝓞 K))
    (principal : (∏ i ∈ half p, P.asIdeal.map
      (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom).IsPrincipal) :
    halfProduct K p (ClassGroup.mk0 ⟨P.asIdeal,mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩)=1 :=
  (criterion K p _).mpr principal

#print axioms criterion
#print axioms prime

end
end Proofs.Beal.VariableOrbitJacobiMap
