module

public import Proofs.Beal.VariableOrbitMotionRoot
public import Proofs.Beal.VariableOrbitInflation
import Mathlib.Tactic

/-! # Extend the radical calculation by prime degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionField
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover VariableLocalization
variable {q : ℕ} [hq : Fact q.Prime]
    {E L K : Type*} [Field E] [Field L] [Field K] [Algebra E L]
    {ζ u : E} {x : L} (τ : Gal(L/E)) (f : L →+* K) (Φ : K →+* K)
local notation "e" => algebraMap E L

theorem extend (deg : Module.finrank E L=q)
    (moved : τ x ≠ x) (base : ∀ v, Φ (f (e v)) = f (e v))
    {i : ℕ} (eq : Φ (f x)=f ((τ^i) x)) (y : L) : Φ (f y)=f ((τ^i) y) := by
  let A : IntermediateField E L :=
    { (Φ.comp f).eqLocusField (f.comp (τ^i).toRingEquiv.toRingHom) with
      algebraMap_mem' := fun z => show Φ (f (e z))=f ((τ^i) (e z)) by
        rw [base,(τ^i).commutes] }
  have hp : Nat.Prime (Module.finrank E L) := deg.symm ▸ hq.out
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime E L hp).eq_bot_or_eq_top A with h|h
  · have hx : x ∈ A := eq
    rw [h] at hx
    obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp hx
    exact (moved (by rw [←hv,τ.commutes])).elim
  · change y ∈ A
    rw [h]
    exact IntermediateField.mem_top

theorem motion (deg : Module.finrank E L=q)
    (hz : IsPrimitiveRoot ζ q) (root : x^q=e u) (nx : x≠0) (moved : τ x ≠ x)
    (base : ∀ v, Φ (f (e v)) = f (e v)) :
    ∃ i : ℕ, i<q ∧ (∀ y, Φ (f y)=f ((τ^i) y)) ∧ (i=0 ↔ Φ (f x)=f x) := by
  obtain ⟨i,hi,eq⟩ := VariableOrbitMotionRoot.index τ f Φ hz root nx moved base
  refine ⟨i,hi,extend τ f Φ deg moved base eq,?_⟩
  constructor
  · intro h
    rw [eq,h,pow_zero]; rfl
  · intro h
    have e₁ := f.injective (eq.symm.trans h)
    rw [VariableOrbitMotionRoot.values τ hz root nx] at e₁
    have one : (τ x/x)^i=1 := mul_right_cancel₀ nx (e₁.trans (one_mul x).symm)
    exact Nat.eq_zero_of_dvd_of_lt ((VariableOrbitMotionRoot.ratio τ root nx moved).dvd_of_pow_eq_one _ one) hi

#print axioms motion

end
end Proofs.Beal.VariableOrbitMotionField
