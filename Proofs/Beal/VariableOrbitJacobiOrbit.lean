module

public import Proofs.Beal.VariableOrbitJacobiVanishing
import Mathlib.Tactic

/-! # The prime orbit with the Jacobi evaluation convention

Membership in the inverse translate of P is tested by evaluating the
forward conjugate. The primitive residue root separates the translates.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiOrbit
open NumberField IsDedekindDomain VariableOrbitJacobiVanishing
open VariableOrbitRaySlopeCharacter (aut)
noncomputable section
set_option maxHeartbeats 750000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (φ : 𝓞 K →+* ZMod ℓ)
    (ker : ∀ x : 𝓞 K, x ∈ P.asIdeal ↔ φ x = 0)

def translate (i : (ZMod p)ˣ) : Ideal (𝓞 K) :=
  P.asIdeal.map (RingOfIntegers.mapRingEquiv (aut K i⁻¹)).toRingHom

instance maximal (i : (ZMod p)ˣ) : (translate P i).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (RingOfIntegers.mapRingEquiv (aut K i⁻¹))

include ker in
theorem mem (i : (ZMod p)ˣ) (x : 𝓞 K) :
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

variable {z : K} (hz : IsPrimitiveRoot z p) (hφ : IsPrimitiveRoot (φ hz.toInteger) p)

include ker hφ in
theorem injective : Function.Injective (fun i : (ZMod p)ˣ => translate P i) := by
  intro i k same
  change translate P i = translate P k at same
  let w := φ hz.toInteger
  let n := (w^(i : ZMod p).val).val
  have cast : (n : ZMod ℓ) = w^(i : ZMod p).val := ZMod.natCast_zmod_val _
  have h : hz.toInteger - (n : 𝓞 K) ∈ translate P i := by
    rw [mem P φ ker,map_sub,map_natCast,acts,map_sub,map_natCast,map_pow,sub_eq_zero]
    exact cast.symm
  rw [same,mem P φ ker,map_sub,map_natCast,acts,map_sub,map_natCast,map_pow,sub_eq_zero,cast] at h
  exact Units.ext (ZMod.val_injective p (hφ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h.symm))

include ker hφ in
theorem coprime {i k : (ZMod p)ˣ} (ne : i ≠ k) :
    IsCoprime (translate P i) (translate P k) :=
  Ideal.isCoprime_of_isMaximal (fun eq => ne (injective P φ ker hz hφ eq))

#print axioms mem
#print axioms injective
#print axioms coprime

end
end Proofs.Beal.VariableOrbitJacobiOrbit
