module

public import Proofs.Beal.VariableOrbitCompositeCarry
import Mathlib.Tactic

/-! # Product with the conjugate for a mixed Jacobi sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeMixedProduct
open NumberField VariableOrbitCompositeCharacter VariableOrbitCompositeMixed
open VariableOrbitRaySlopeCharacter (aut)
open VariableQuotient (j jO)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {z : K} {hz : IsPrimitiveRoot z N} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}
local notation "U" => (ZMod N)ˣ

theorem conjugate_character (fit : Fits hz φ χ) :
    χ.ringHomComp ((algebraMap (𝓞 K) K).comp (jO K).toRingHom) =
      (χ.ringHomComp (algebraMap (𝓞 K) K))⁻¹ := by
  apply MulChar.ext
  intro x
  obtain ⟨n,e,_⟩ := fit x
  rw [MulChar.inv_apply_eq_inv',MulChar.ringHomComp_apply,MulChar.ringHomComp_apply,e]
  change j K (z^n) = (z^n)⁻¹
  let ψ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply ψ.injective
  rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one
    (by rw [←map_pow,pow_right_comm,hz.pow_eq_one,one_pow,map_one]) (NeZero.ne N)

theorem conjugate (fit : Fits hz φ χ) (k : U) :
    (twist χ k).ringHomComp ((algebraMap (𝓞 K) K).comp (jO K).toRingHom) =
      ((twist χ k).ringHomComp (algebraMap (𝓞 K) K))⁻¹ := by
  rw [twist,←MulChar.ringHomComp_pow,←MulChar.ringHomComp_pow,
    conjugate_character fit,inv_pow]

theorem product (fit : Fits hz φ χ) (hφ : IsPrimitiveRoot (φ hz.toInteger) N)
    (large : 2<N) (k : U) (ne : k≠ -1) :
    jacobiSum χ (twist χ k) * jO K (jacobiSum χ (twist χ k))=(ℓ:𝓞 K) := by
  let ι := algebraMap (𝓞 K) K
  have inj : Function.Injective ι := Subtype.val_injective
  have diff : ringChar K ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq K 0,ZMod.ringChar_zmod_n]
    exact hl.out.ne_zero.symm
  have nc := (primitive hφ fit).ne_one (by omega)
  obtain ⟨nd,ns⟩ := VariableOrbitCompositeMixed.nontrivial fit hφ large k ne
  have x : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff inj).mpr nc
  have y : (twist χ k).ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff inj).mpr nd
  have xy : χ.ringHomComp ι * (twist χ k).ringHomComp ι ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff inj).mpr ns
  have h := jacobiSum_mul_jacobiSum_inv diff x y xy
  rw [← conjugate_character fit,← conjugate fit,
    jacobiSum_ringHomComp,jacobiSum_ringHomComp,ZMod.card] at h
  apply inj
  rw [map_mul,map_natCast]
  exact h

theorem exists_sum [IsCyclotomicExtension {N} ℚ K] (large : 2<N)
    (hz : IsPrimitiveRoot z N) (φ : 𝓞 K →+* ZMod ℓ)
    (hφ : IsPrimitiveRoot (φ hz.toInteger) N) (k : U) (ne : k≠ -1) :
    ∃ J : 𝓞 K, J * jO K J=(ℓ:𝓞 K) ∧ ∀ i ∈ lower k,
      φ (RingOfIntegers.mapRingEquiv (aut K i) J)=0 := by
  let _ : Fact (1<N) := ⟨by omega⟩
  obtain ⟨χ,fit⟩ := character hz φ hφ
  exact ⟨jacobiSum χ (twist χ k),product fit hφ large k ne,VariableOrbitCompositeCarry.vanishes hφ fit k⟩

#print axioms conjugate_character
#print axioms conjugate
#print axioms product
#print axioms exists_sum
end
end Proofs.Beal.VariableOrbitCompositeMixedProduct
