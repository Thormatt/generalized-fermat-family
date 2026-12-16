module

public import Proofs.Beal.VariableOrbitJacobiConjugate
public import Proofs.Beal.VariableOrbitJacobiNorm
public import Proofs.Beal.VariableOrbitJacobiMap
import Mathlib.Tactic

/-! # The ideal of the Jacobi sum is the lower half of the conjugate primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiDivisor
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
open IsDedekindDomain
open VariableOrbitJacobiOrbit (translate)
variable {ℓ : ℕ} [hl : Fact ℓ.Prime] (P : HeightOneSpectrum (𝓞 K))
    (φ : 𝓞 K →+* ZMod ℓ) (ker : ∀ x, x∈P.asIdeal ↔ φ x=0)
    (hφ : IsPrimitiveRoot (φ hz.toInteger) p)

include hz ker hφ
theorem principal (large : 2<p) :
    (∏ i ∈ half p, translate P i).IsPrincipal := by
  obtain ⟨J,mul,van⟩ := VariableOrbitJacobiProduct.exists_sum large hz φ hφ
  let A := ∏ i ∈ half p, translate P i
  let B := ∏ i ∈ (half p)ᶜ, translate P i
  have full : A * B = Ideal.span {(ℓ:𝓞 K)} :=
    (prod_mul_prod_compl _ _).trans (VariableOrbitJacobiNorm.factor P φ ker hz hφ)
  have small : A ∣ Ideal.span {J} := by
    apply prod_dvd_of_coprime
    · intro i _ k _ ne
      exact VariableOrbitJacobiOrbit.coprime P φ ker hz hφ ne
    intro i hi
    rw [Ideal.dvd_span_singleton,VariableOrbitJacobiOrbit.mem P φ ker]
    exact van i ((mem i).mp hi)
  have big : B ∣ Ideal.span {jO K J} := by
    apply prod_dvd_of_coprime
    · intro i _ k _ ne
      exact VariableOrbitJacobiOrbit.coprime P φ ker hz hφ ne
    intro i hi
    have lt : 2*((-i:U):ZMod p).val<p := by
      let _ : NeZero (i:ZMod p) := ⟨Units.ne_zero i⟩
      rw [Units.val_neg,ZMod.val_neg_of_ne_zero (i:ZMod p)]
      rw [mem_compl,VariableOrbitJacobiInterface.mem] at hi
      obtain ⟨k,eq⟩ := hp.out.odd_of_ne_two large.ne'
      omega
    have compat : RingOfIntegers.mapRingEquiv (aut K i) (jO K J) =
        RingOfIntegers.mapRingEquiv (aut K (-i)) J := by
      rw [←mul_neg_one i,map_mul,VariableOrbitJacobiConjugate.conjugation hz]
      rfl
    rw [Ideal.dvd_span_singleton,VariableOrbitJacobiOrbit.mem P φ ker,compat]
    exact van (-i) lt
  have non : A*B ≠ 0 := by
    rw [full,Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hl.out.ne_zero
  have rev : Ideal.span {J} ∣ A := by
    rw [←mul_dvd_mul_iff_right (mul_ne_zero_iff.mp non).2,full,←mul,
      ←Ideal.span_singleton_mul_span_singleton]
    exact mul_dvd_mul_left _ big
  exact ⟨J,le_antisymm (Ideal.dvd_iff_le.mp rev) (Ideal.dvd_iff_le.mp small)⟩

#print axioms principal

end
end Proofs.Beal.VariableOrbitJacobiDivisor
