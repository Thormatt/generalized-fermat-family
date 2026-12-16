module

public import Proofs.Beal.VariableOrbitJacobiMixedProduct
public import Proofs.Beal.VariableOrbitJacobiConjugate
public import Proofs.Beal.VariableOrbitJacobiNorm
import Mathlib.Tactic

/-! # Principal products of split primes for every mixed no-carry row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiMixedDivisor
open Finset NumberField IsDedekindDomain
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitJacobiMixed (lower opposite)
open VariableOrbitJacobiOrbit (translate)
open VariableQuotient (jO)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    {ℓ : ℕ} [hl : Fact ℓ.Prime] (P : HeightOneSpectrum (𝓞 K))
    (φ : 𝓞 K →+* ZMod ℓ) (ker : ∀ x, x∈P.asIdeal ↔ φ x=0)
    (hφ : IsPrimitiveRoot (φ hz.toInteger) p)
local notation "U" => (ZMod p)ˣ

include hz ker hφ

theorem exact_product (k : U) (ne : k≠ -1) (J : 𝓞 K)
    (mul : J*jO K J=(ℓ:𝓞 K)) (van : ∀ i ∈ lower k,
      φ (RingOfIntegers.mapRingEquiv (aut K i) J)=0) :
    ∏ i ∈ lower k, translate P i = Ideal.span {J} := by
  let A := ∏ i ∈ lower k, translate P i
  let B := ∏ i ∈ (lower k)ᶜ, translate P i
  have full : A * B = Ideal.span {(ℓ:𝓞 K)} :=
    (prod_mul_prod_compl _ _).trans (VariableOrbitJacobiNorm.factor P φ ker hz hφ)
  have small : A ∣ Ideal.span {J} := by
    apply prod_dvd_of_coprime
    · intro i _ j _ h
      exact VariableOrbitJacobiOrbit.coprime P φ ker hz hφ h
    intro i hi
    rw [Ideal.dvd_span_singleton,VariableOrbitJacobiOrbit.mem P φ ker]
    exact van i hi
  have big : B ∣ Ideal.span {jO K J} := by
    apply prod_dvd_of_coprime
    · intro i _ j _ h
      exact VariableOrbitJacobiOrbit.coprime P φ ker hz hφ h
    intro i hi
    have compat : RingOfIntegers.mapRingEquiv (aut K i) (jO K J) =
        RingOfIntegers.mapRingEquiv (aut K (-i)) J := by
      rw [←mul_neg_one i,map_mul,VariableOrbitJacobiConjugate.conjugation hz]
      rfl
    rw [Ideal.dvd_span_singleton,VariableOrbitJacobiOrbit.mem P φ ker,compat]
    exact van (-i) (opposite k ne i (mem_compl.mp hi))
  have non : A*B ≠ 0 := by
    rw [full,Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hl.out.ne_zero
  have rev : Ideal.span {J} ∣ A := by
    rw [←mul_dvd_mul_iff_right (mul_ne_zero_iff.mp non).2,full,←mul,
      ←Ideal.span_singleton_mul_span_singleton]
    exact mul_dvd_mul_left _ big
  exact le_antisymm (Ideal.dvd_iff_le.mp rev) (Ideal.dvd_iff_le.mp small)

theorem principal (large : 2<p) (k : U) (ne : k≠ -1) :
    (∏ i ∈ lower k, translate P i).IsPrincipal := by
  obtain ⟨J,mul,van⟩ := VariableOrbitJacobiMixedProduct.exists_sum large hz φ hφ k ne
  exact ⟨J,exact_product hz P φ ker hφ k ne J mul van⟩

#print axioms exact_product
#print axioms principal
end
end Proofs.Beal.VariableOrbitJacobiMixedDivisor
