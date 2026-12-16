module

public import Proofs.Beal.VariableOrbitJacobiMixedDivisor
public import Proofs.Beal.VariableOrbitJacobiTotal
public import Proofs.Beal.VariableOrbitJacobiPower
public import Proofs.Beal.VariableOrbitJacobiNorm
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Full residue-weight relation on a fractional ideal supported at split primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiFull
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitJacobiMixed (lower)
open FractionalIdeal VariableQuotient
open scoped nonZeroDivisors
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
section
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

def product (S : Finset U) : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) where
  toFun c := ∏ i ∈ S, action K (aut K i⁻¹) c
  map_one' := by simp
  map_mul' := by intro x y; simp only [map_mul,prod_mul_distrib]

theorem criterion (S : Finset U) (I : (Ideal (𝓞 K))⁰) :
    product K S (ClassGroup.mk0 I)=1 ↔
      (∏ i ∈ S, I.val.map (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom).IsPrincipal := by
  let σ (i : (ZMod p)ˣ) := RingOfIntegers.mapRingEquiv (aut K i⁻¹)
  let J (i : (ZMod p)ˣ) : (Ideal (𝓞 K))⁰ :=
    ⟨I.val.map (σ i).toRingHom, mem_nonZeroDivisors_of_ne_zero (by
      intro h
      exact nonZeroDivisors.ne_zero I.prop
        ((Ideal.map_eq_bot_iff_of_injective (σ i).injective).mp h))⟩
  have eq : product K S (ClassGroup.mk0 I) = ClassGroup.mk0 (∏ i ∈ S, J i) := by
    rw [map_prod]
    change (∏ i ∈ S, action K (aut K i⁻¹) (ClassGroup.mk0 I)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ExceptionalUnramifiedCharacter.action_eq,ClassGroup.mulEquiv_mk0]
    rfl
  rw [eq,ClassGroup.mk0_eq_one_iff (∏ i ∈ S, J i).property,Submonoid.coe_finsetProd]


end
open VariableOrbitRayQuotientAction (X)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
include hz in
theorem annihilate (large : 2<p) (hq : q≠0)
    {a b : ℤ} (hab : IsCoprime a b) {I : (FI K)ˣ}
    (hr : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z)) :
    ∏ i : U, (action K (aut K i⁻¹) (ClassGroup.mk K I))^(i:ZMod p).val=1 := by
  apply VariableOrbitJacobiTotal.weighted
  · apply VariableOrbitJacobiIdeal.on_support K (product K (univ : Finset U)) I
    intro P support
    obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitJacobiPlaces.split_of_coprime hq hz hab hr P support
    apply (criterion K univ _).mpr
    exact ⟨ℓ,VariableOrbitJacobiNorm.factor P φ ker hz hφ⟩
  · intro k ne
    apply VariableOrbitJacobiIdeal.on_support K (product K (lower k)) I
    intro P support
    obtain ⟨ℓ,hl,φ,ker,hφ⟩ := VariableOrbitJacobiPlaces.split_of_coprime hq hz hab hr P support
    apply (criterion K (lower k) _).mpr
    exact VariableOrbitJacobiMixedDivisor.principal hz P φ ker hφ large k ne

#print axioms criterion
#print axioms annihilate

end
end Proofs.Beal.VariableOrbitJacobiFull
