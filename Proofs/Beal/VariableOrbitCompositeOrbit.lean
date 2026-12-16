module

public import Proofs.Beal.VariableOrbitRaySlopeCharacter
public import Proofs.Beal.VariableOrbitCompositePlace
import Mathlib.Tactic

/-! # The prime orbit with the Jacobi evaluation convention

Membership in the inverse translate of P is tested by evaluating the
forward conjugate. The primitive residue root separates the translates.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeOrbit
open NumberField IsDedekindDomain
open VariableOrbitRaySlopeCharacter (aut root)
noncomputable section
set_option maxHeartbeats 750000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (φ : 𝓞 K →+* ZMod ℓ)
    (ker : ∀ x : 𝓞 K, x ∈ P.asIdeal ↔ φ x = 0)

theorem acts {z : K} (hz : IsPrimitiveRoot z N) (i : (ZMod N)ˣ) :
    RingOfIntegers.mapRingEquiv (aut K i) hz.toInteger = hz.toInteger^(i : ZMod N).val :=
  Subtype.ext (root hz i)

open IsCyclotomicExtension.Rat
open VariableQuotient (j)
variable [IsCMField K] in
theorem conjugation {z : K} (hz : IsPrimitiveRoot z N) : aut K (-1 : (ZMod N)ˣ)=(j K).toRingEquiv := by
  let σ := (galEquivZMod N K).symm (-1)
  have hc : j K z = z⁻¹ := by
    let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
    apply (Complex.inv_eq_conj _).symm
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hz.pow_eq_one,map_one])
      (NeZero.ne N)
  have hs : σ z = z⁻¹ := by
    change aut K (-1 : (ZMod N)ˣ) z = _
    rw [root hz]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,hz.pow_eq_one_iff_dvd,←ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,Units.val_neg,Units.val_one,neg_add_cancel]
  have eq := (hz.powerBasis ℚ).algHom_ext (f := σ.toAlgHom)
    (g := ((j K).restrictScalars ℚ).toAlgHom)
    (by rw [IsPrimitiveRoot.powerBasis_gen]; exact hs.trans hc.symm)
  exact RingEquiv.ext (fun x => DFunLike.congr_fun eq x)

def translate (i : (ZMod N)ˣ) : Ideal (𝓞 K) :=
  P.asIdeal.map (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom

instance maximal (i : (ZMod N)ˣ) : (translate P i).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (RingOfIntegers.mapRingEquiv (aut K i⁻¹))

include ker in
theorem mem (i : (ZMod N)ˣ) (x : 𝓞 K) :
    x ∈ translate P i ↔ φ (RingOfIntegers.mapRingEquiv (aut K i) x) = 0 := by
  have e : RingOfIntegers.mapRingEquiv (aut K i⁻¹)
      (RingOfIntegers.mapRingEquiv (aut K i) x) = x := by
    apply Subtype.ext
    change aut K i⁻¹ (aut K i (x : K)) = (x : K)
    rw [map_inv]
    exact (aut K i).symm_apply_apply _
  rw [←ker]
  have t := Ideal.apply_mem_of_equiv_iff (I:=P.asIdeal)
    (f:=RingOfIntegers.mapRingEquiv (aut K i⁻¹))
    (x:=RingOfIntegers.mapRingEquiv (aut K i) x)
  rw [e] at t
  exact t

variable {z : K} (hz : IsPrimitiveRoot z N) (hφ : IsPrimitiveRoot (φ hz.toInteger) N)

include ker hφ in
theorem injective : Function.Injective (fun i : (ZMod N)ˣ => translate P i) := by
  intro i k same
  change translate P i = translate P k at same
  let w := φ hz.toInteger
  let n := (w^(i : ZMod N).val).val
  have cast : (n : ZMod ℓ) = w^(i : ZMod N).val := ZMod.natCast_zmod_val _
  have h : hz.toInteger - (n : 𝓞 K) ∈ translate P i := by
    rw [mem P φ ker,map_sub,map_natCast,acts,map_sub,map_natCast,map_pow,sub_eq_zero]
    exact cast.symm
  rw [same,mem P φ ker,map_sub,map_natCast,acts,map_sub,map_natCast,map_pow,sub_eq_zero,cast] at h
  exact Units.ext (ZMod.val_injective N (hφ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h.symm))

include ker hφ in
theorem coprime {i k : (ZMod N)ˣ} (ne : i ≠ k) :
    IsCoprime (translate P i) (translate P k) :=
  Ideal.isCoprime_of_isMaximal (fun eq => ne (injective P φ ker hz hφ eq))

#print axioms acts
#print axioms conjugation
#print axioms mem
#print axioms injective
#print axioms coprime

end
end Proofs.Beal.VariableOrbitCompositeOrbit
