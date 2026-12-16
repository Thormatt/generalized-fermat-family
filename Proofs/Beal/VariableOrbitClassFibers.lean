module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-! # Bounding the fibres of the rational prime under a height-one prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassFibers

open NumberField IsDedekindDomain Ideal
noncomputable section

abbrev Spec (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

def rational (P : Spec K) : ℕ := (exists_prime_and_absNorm_eq_pow P.asIdeal).choose

theorem rational_spec (P : Spec K) :
    ∃ e : ℕ, 0 < e ∧ (rational P : 𝓞 K) ∈ P.asIdeal ∧ (rational P).Prime ∧
      absNorm P.asIdeal = (rational P)^e :=
  (exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec

theorem rational_prime (P : Spec K) : (rational P).Prime :=
  (rational_spec P).choose_spec.2.2.1

theorem rational_of_prime (P : Spec K) (h : (absNorm P.asIdeal).Prime) :
    rational P = absNorm P.asIdeal := by
  obtain ⟨e, he, _, hℓ, hN⟩ := rational_spec P
  have d : rational P ∣ absNorm P.asIdeal := hN ▸ dvd_pow_self _ he.ne'
  exact ((Nat.dvd_prime h).mp d).resolve_left hℓ.ne_one

theorem square_le (P : Spec K) (h : ¬(absNorm P.asIdeal).Prime) :
    (rational P)^2 ≤ absNorm P.asIdeal := by
  obtain ⟨e, he, _, hℓ, hN⟩ := rational_spec P
  have ne : e ≠ 1 := by
    rintro rfl
    exact h (by simpa [hN] using hℓ)
  rw [hN]
  exact Nat.pow_le_pow_right hℓ.pos (by omega)

private theorem belongs (P : Spec K) {ℓ : ℕ} (h : rational P = ℓ) :
    P.asIdeal ∈ (span {(ℓ : ℤ)}).primesOver (𝓞 K) := by
  subst ℓ
  obtain ⟨_, _, mem, hp, _⟩ := rational_spec P
  refine ⟨P.isPrime, (liesOver_span_iff P.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr ?_⟩
  simpa using mem

/-- Every finite sample contains at most the field degree many primes over each integer. -/
theorem card (s : Finset (Spec K)) (ℓ : ℕ) :
    (s.filter fun P => rational P = ℓ).card ≤ Module.finrank ℚ K := by
  classical
  by_cases hp : ℓ.Prime
  · let I := span {(ℓ : ℤ)}
    have : I.IsPrime := isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
    let : Fintype (I.primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) I).fintype
    let f : ↥(s.filter fun P => rational P = ℓ) → I.primesOver (𝓞 K) :=
      fun P => ⟨P.1.asIdeal, belongs P.1 (Finset.mem_filter.mp P.2).2⟩
    have inj : Function.Injective f := by
      intro x y e
      exact Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val e))
    refine le_trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj :
      _ ≤ Fintype.card (I.primesOver (𝓞 K))) ?_
    rw [← RingOfIntegers.rank, ← sum_ramification_inertia_eq_finrank I (𝓞 K),
      ← Finset.card_univ, Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro P _
    have : P.val.IsPrime := P.2.1
    exact Nat.mul_pos (ramificationIdx_pos ℤ P.1) (inertiaDeg_pos P.1 ℤ)
  · have ne (P : Spec K) : rational P ≠ ℓ := fun h => hp (h ▸ rational_prime P)
    simp [ne]

#print axioms card

end
end Proofs.Beal.VariableOrbitClassFibers
