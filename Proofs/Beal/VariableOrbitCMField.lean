module

public import Proofs.Beal.VariableOrbitRankCriterion
import Mathlib.Tactic

/-! # Complex conjugation on the subfield fixed by q-inversion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMField
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableAwayFields
open VariableOrbitRankInvolutions (τ conjugation)
open VariableOrbitRankSubfield (F θ₀)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

theorem cm : IsCMField (F E h) := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let u : F E h := ⟨z E h, (VariableOrbitRankSubfield.mem_fixed E h _).mpr
    (VariableOrbitRankInvolutions.τ_z E h)⟩
  have hu : IsPrimitiveRoot u p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap (F E h) E) (z_primitive E h) (algebraMap (F E h) E).injective
  let _ : IsTotallyComplex (F E h) := by
    let t := IntermediateField.adjoin ℚ ({u} : Set (F E h))
    let _ : IsCyclotomicExtension {p} ℚ t := hu.intermediateField_adjoin_isCyclotomicExtension ℚ
    let _ : IsTotallyComplex t := IsCyclotomicExtension.Rat.isTotallyComplex t h.odd
    exact isTotallyComplex_of_algebra t (F E h)
  exact IsCMField.of_isAbelianGalois (F E h)

attribute [scoped instance] cm

theorem theta : θ₀ E h = (IsCMField.complexConj (F E h)).toRingEquiv := by
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  let ι := algebraMap (F E h) E
  apply RingEquiv.ext
  intro x
  apply (φ.comp ι).injective
  change φ (ι (θ₀ E h x)) = (φ.comp ι) (IsCMField.complexConj (F E h) x)
  have he : ι (θ₀ E h x) = IsCMField.complexConj E (ι x) := by
    change _ = conjugation E h (ι x)
    rw [← VariableOrbitRankInvolutions.rev]
    change j E h (ι x) = j E h (τ E h (ι x))
    rw [show τ E h (ι x) = ι x from VariableOrbitRankSubfield.fixed E h x]
  rw [he, IsCMField.complexEmbedding_complexConj, IsCMField.complexEmbedding_complexConj]
  rfl

variable [ho : Fact (Odd q)]
include ho in
theorem degree : Module.finrank ℚ (F E h) = (p-1)*(q-1)/2 := by
  have hf := Module.finrank_mul_finrank ℚ (F E h) E
  rw [VariableOrbitRankSubfield.degree, IsCyclotomicExtension.Rat.finrank (p*q) E,
    Nat.totient_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm),
    Nat.totient_prime hp.out, Nat.totient_prime hq.out] at hf
  omega

#print axioms cm
#print axioms theta
#print axioms degree

end
end Proofs.Beal.VariableOrbitCMField
