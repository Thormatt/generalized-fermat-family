module

public import Proofs.Beal.VariableOrbitJacobiCarry
public import Proofs.Beal.VariableOrbitJacobiProduct
import Mathlib.Tactic

/-! # Product with the conjugate for a mixed Jacobi sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiMixedProduct
open NumberField VariableOrbitJacobiCharacter VariableOrbitJacobiMixed
open VariableOrbitRaySlopeCharacter (aut)
open VariableQuotient (jO)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {z : K} {hz : IsPrimitiveRoot z p} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}
local notation "U" => (ZMod p)ˣ

theorem conjugate (fit : Fits hz φ χ) (k : U) :
    (twist χ k).ringHomComp ((algebraMap (𝓞 K) K).comp (jO K).toRingHom) =
      ((twist χ k).ringHomComp (algebraMap (𝓞 K) K))⁻¹ := by
  rw [twist,←MulChar.ringHomComp_pow,←MulChar.ringHomComp_pow,
    VariableOrbitJacobiProduct.conjugate_character fit,inv_pow]

theorem product (fit : Fits hz φ χ) (nc : χ≠1) (k : U) (ne : k≠ -1) :
    jacobiSum χ (twist χ k) * jO K (jacobiSum χ (twist χ k))=(ℓ:𝓞 K) := by
  let ι := algebraMap (𝓞 K) K
  have inj : Function.Injective ι := Subtype.val_injective
  have diff : ringChar K ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq K 0,ZMod.ringChar_zmod_n]
    exact hl.out.ne_zero.symm
  obtain ⟨nd,ns⟩ := VariableOrbitJacobiMixed.nontrivial fit nc k ne
  have x : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff inj).mpr nc
  have y : (twist χ k).ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff inj).mpr nd
  have xy : χ.ringHomComp ι * (twist χ k).ringHomComp ι ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff inj).mpr ns
  have h := jacobiSum_mul_jacobiSum_inv diff x y xy
  rw [← VariableOrbitJacobiProduct.conjugate_character fit,← conjugate fit,
    jacobiSum_ringHomComp,jacobiSum_ringHomComp,ZMod.card] at h
  apply inj
  rw [map_mul,map_natCast]
  exact h

theorem exists_sum [IsCyclotomicExtension {p} ℚ K] (large : 2<p)
    (hz : IsPrimitiveRoot z p) (φ : 𝓞 K →+* ZMod ℓ)
    (hφ : IsPrimitiveRoot (φ hz.toInteger) p) (k : U) (ne : k≠ -1) :
    ∃ J : 𝓞 K, J * jO K J=(ℓ:𝓞 K) ∧ ∀ i ∈ lower k,
      φ (RingOfIntegers.mapRingEquiv (aut K i) J)=0 := by
  obtain ⟨χ,fit,nc,_⟩ := character large hz φ hφ
  exact ⟨jacobiSum χ (twist χ k),product fit nc k ne,VariableOrbitJacobiCarry.vanishes hφ fit k⟩

#print axioms conjugate
#print axioms product
#print axioms exists_sum
end
end Proofs.Beal.VariableOrbitJacobiMixedProduct
