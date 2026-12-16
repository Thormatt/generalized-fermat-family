module

public import Proofs.Beal.VariableOrbitJacobiVanishing
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Integral Jacobi sum with prescribed vanishing and conjugate product

Pass to the fraction field only for the Jacobi product identity. The
witness and all reductions remain in the ring of integers throughout.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiProduct
open NumberField VariableOrbitJacobiCharacter VariableOrbitJacobiVanishing
open VariableOrbitRaySlopeCharacter (aut)
open VariableQuotient (j jO)
noncomputable section
set_option maxHeartbeats 900000

variable {p ℓ : ℕ} [Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K}
    {hz : IsPrimitiveRoot z p} {φ : 𝓞 K →+* ZMod ℓ}
    {χ : MulChar (ZMod ℓ) (𝓞 K)}

theorem conjugate_character (fit : Fits hz φ χ) :
    χ.ringHomComp ((algebraMap (𝓞 K) K).comp (jO K).toRingHom) =
      (χ.ringHomComp (algebraMap (𝓞 K) K))⁻¹ := by
  apply MulChar.ext
  intro x
  obtain ⟨n,e,_⟩ := fit x
  rw [MulChar.inv_apply_eq_inv',MulChar.ringHomComp_apply,MulChar.ringHomComp_apply,e]
  change j K (z^n) = (z^n)⁻¹
  rw [map_pow,VariableQuotient.conjugate hz,inv_pow]

theorem product (fit : Fits hz φ χ) (ne : χ ≠ 1) (sq : χ * χ ≠ 1) :
    jacobiSum χ χ * jO K (jacobiSum χ χ) = (ℓ : 𝓞 K) := by
  let ι := algebraMap (𝓞 K) K
  have inj : Function.Injective ι := Subtype.val_injective
  have diff : ringChar K ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq K 0,ZMod.ringChar_zmod_n]
    exact hl.out.ne_zero.symm
  have nc : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff inj).mpr ne
  have ns : χ.ringHomComp ι * χ.ringHomComp ι ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff inj).mpr sq
  have h := jacobiSum_mul_jacobiSum_inv diff nc nc ns
  rw [← conjugate_character fit, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ZMod.card] at h
  apply inj
  rw [map_mul,map_natCast]
  exact h

theorem exists_sum [IsCyclotomicExtension {p} ℚ K] (large : 2 < p)
    (hz : IsPrimitiveRoot z p) (φ : 𝓞 K →+* ZMod ℓ)
    (hφ : IsPrimitiveRoot (φ hz.toInteger) p) :
    ∃ J : 𝓞 K, J * jO K J = (ℓ : 𝓞 K) ∧ ∀ i : (ZMod p)ˣ, 2*(i:ZMod p).val < p →
      φ (RingOfIntegers.mapRingEquiv (aut K i) J) = 0 := by
  obtain ⟨χ,fit,ne,sq⟩ := character large hz φ hφ
  exact ⟨jacobiSum χ χ, product fit ne sq, vanishes hφ fit⟩

#print axioms conjugate_character
#print axioms product
#print axioms exists_sum

end
end Proofs.Beal.VariableOrbitJacobiProduct
