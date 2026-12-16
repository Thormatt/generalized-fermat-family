module

public import Proofs.Beal.VariableOrbitCompositeOrbit
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # Exact product of the split prime orbit

Each translate has norm ℓ. Pairwise coprimality gives divisibility
and the rank φ(N) leaves norm one for the remaining factor.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeNorm
open NumberField IsDedekindDomain VariableOrbitCompositeOrbit
open VariableOrbitRaySlopeCharacter (aut)
noncomputable section
set_option maxHeartbeats 900000

variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (φ : 𝓞 K →+* ZMod ℓ)
    (ker : ∀ x : 𝓞 K, x ∈ P.asIdeal ↔ φ x = 0)

include ker in
theorem norm (i : (ZMod N)ˣ) : Ideal.absNorm (translate P i) = ℓ := by
  let f := φ.comp (RingOfIntegers.mapRingEquiv (aut K i)).toRingHom
  have e : translate P i = RingHom.ker f := Ideal.ext (mem P φ ker i)
  have onto : Function.Surjective f := fun a =>
    ⟨(a.val : 𝓞 K),(map_natCast f a.val).trans (ZMod.natCast_zmod_val a)⟩
  rw [e,Ideal.absNorm_apply]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective onto).toEquiv).trans
    ((Nat.card_eq_fintype_card).trans (ZMod.card _))

include ker in
theorem factor {z : K} (hz : IsPrimitiveRoot z N) (hφ : IsPrimitiveRoot (φ hz.toInteger) N) :
    (∏ i : (ZMod N)ˣ, translate P i) = Ideal.span {(ℓ : 𝓞 K)} := by
  let A := ∏ i : (ZMod N)ˣ, translate P i
  have dvd : A ∣ Ideal.span {(ℓ : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ ne => coprime P φ ker hz hφ ne
    · intro i _
      rw [Ideal.dvd_span_singleton,mem P φ ker,map_natCast,map_natCast,ZMod.natCast_self]
  have count : Ideal.absNorm A = ℓ^(Nat.totient N) := by
    unfold A
    rw [map_prod]
    simp only [norm P φ ker,Finset.prod_const,Finset.card_univ,
      ZMod.card_units_eq_totient]
  obtain ⟨B,hB⟩ := dvd
  have eq := congrArg Ideal.absNorm hB
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,
    IsCyclotomicExtension.Rat.finrank N K,map_mul,count] at eq
  have one : Ideal.absNorm B = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hl.out.pos _)
    (eq.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff,←Ideal.one_eq_top] at one
  rw [hB,one,mul_one]

#print axioms norm
#print axioms factor

end
end Proofs.Beal.VariableOrbitCompositeNorm
