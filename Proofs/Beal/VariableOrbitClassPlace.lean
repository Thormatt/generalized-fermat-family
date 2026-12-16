module

public import Proofs.Beal.VariableOrbitJacobiSplit
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # Reduction of a primitive root at a prime ideal of prime norm -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassPlace
open NumberField IsDedekindDomain
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsPrimitiveRoot z p) (P : HeightOneSpectrum (𝓞 K))
    (norm : (Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal ≠ p)

include norm in
theorem fixed :
    ∃ φ : 𝓞 K →+* ZMod (Ideal.absNorm P.asIdeal),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) p := by
  let R := 𝓞 K ⧸ P.asIdeal
  let _ := Fintype.ofFinite R
  let _ : Fact (Ideal.absNorm P.asIdeal).Prime := ⟨norm.1⟩
  have card : Fintype.card R = Ideal.absNorm P.asIdeal := by
    rw [←Nat.card_eq_fintype_card,Ideal.absNorm_apply]
    rfl
  let e := (ZMod.ringEquivOfPrime R norm.1 card).symm
  let φ := e.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)
  refine ⟨φ,?_,VariableOrbitJacobiSplit.primitive hz φ ?_⟩
  · intro x
    change x ∈ P.asIdeal ↔ e (Ideal.Quotient.mk P.asIdeal x)=0
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  · exact (ZMod.natCast_eq_zero_iff _ _).not.mpr
      ((Nat.prime_dvd_prime_iff_eq norm.1 hp.out).not.mpr norm.2)

include norm in
theorem split :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (φ : 𝓞 K →+* ZMod ℓ),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) p :=
  ⟨_,⟨norm.1⟩,fixed hz P norm⟩

#print axioms fixed
#print axioms split
end
end Proofs.Beal.VariableOrbitClassPlace
