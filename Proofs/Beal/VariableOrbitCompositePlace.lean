module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # Reduction of arbitrary roots of unity at a prime norm coprime to the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositePlace
open NumberField IsDedekindDomain
noncomputable section

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z N)

omit [NumberField K] in
theorem primitive {F : Type*} [Field F] (φ : 𝓞 K →+* F) (away : (N:F)≠0) :
    IsPrimitiveRoot (φ hz.toInteger) N := by
  have h := hz.toInteger_isPrimitiveRoot
  refine ⟨by rw [←map_pow,h.pow_eq_one,map_one],?_⟩
  intro a ha
  apply h.dvd_of_pow_eq_one
  by_contra ne
  have v : ∑ i ∈ Finset.range N, (hz.toInteger^a)^i=0 :=
    (mul_eq_zero.mp ((mul_geom_sum (hz.toInteger^a) N).trans
      (sub_eq_zero.mpr (by rw [pow_right_comm,h.pow_eq_one,one_pow])))).resolve_left
        (sub_ne_zero.mpr ne)
  have e := congrArg φ v
  simp only [map_sum,map_pow,ha,one_pow,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,map_zero] at e
  exact away e

variable (P : HeightOneSpectrum (𝓞 K))
    (norm : (Ideal.absNorm P.asIdeal).Prime ∧ ¬ Ideal.absNorm P.asIdeal ∣ N)

include norm in
theorem fixed :
    ∃ φ : 𝓞 K →+* ZMod (Ideal.absNorm P.asIdeal),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) N := by
  let R := 𝓞 K ⧸ P.asIdeal
  let _ := Fintype.ofFinite R
  let _ : Fact (Ideal.absNorm P.asIdeal).Prime := ⟨norm.1⟩
  have card : Fintype.card R = Ideal.absNorm P.asIdeal := by
    rw [←Nat.card_eq_fintype_card,Ideal.absNorm_apply]
    rfl
  let e := (ZMod.ringEquivOfPrime R norm.1 card).symm
  let φ := e.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)
  refine ⟨φ,?_,primitive hz φ ?_⟩
  · intro x
    change x ∈ P.asIdeal ↔ e (Ideal.Quotient.mk P.asIdeal x)=0
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  · exact (ZMod.natCast_eq_zero_iff _ _).not.mpr norm.2

include norm in
theorem split :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (φ : 𝓞 K →+* ZMod ℓ),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) N :=
  ⟨_,⟨norm.1⟩,fixed hz P norm⟩

#print axioms primitive
#print axioms fixed
#print axioms split
end
end Proofs.Beal.VariableOrbitCompositePlace
