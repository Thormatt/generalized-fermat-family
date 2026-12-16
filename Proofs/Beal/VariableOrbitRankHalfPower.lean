module

public import Proofs.Beal.VariableOrbitRankInvolutions
import Mathlib.Tactic

/-! # The tame involution is the half turn on every power class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankHalfPower
noncomputable section

open NumberField VariableCover VariableLocalization VariableAwayFields
open VariableOrbitRankInvolutions (τ commute rev)
open VariableOrbitRayTame (gal)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {p q g : ℕ} {F : Type*} [Field F]

theorem iterate (q : ℕ) (A : F ≃+* F) (n : ℕ) (c : PowerClasses q F) :
    powerMap q (A^n).toRingHom c = (powerMap q A.toRingHom)^[n] c := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (powers q F) c
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Function.iterate_succ_apply',←ih]
    rfl

variable [hp : Fact p.Prime] [hq : Fact q.Prime] [Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ" => AlgEquiv.toRingEquiv (gal h E gen)

theorem lift : τ E h = σ^((q-1)/2) := by
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  apply mul_right_cancel (b:=j E h)
  rw [←commute,rev]
  exact (VariableOrbitRayEvenConjugate.conjugation gen E h).symm

theorem half (c : PowerClasses q E) :
    powerMap q (τ E h).toRingHom c = (powerMap q (σ).toRingHom)^[(q-1)/2] c := by
  rw [lift E h gen,iterate]

theorem exists_power : ∃ k : ℕ, ∀ c : PowerClasses q E,
    powerMap q (τ E h).toRingHom c = (powerMap q (σ).toRingHom)^[k] c :=
  ⟨(q-1)/2,half E h gen⟩

#print axioms lift
#print axioms half
#print axioms exists_power

end
end Proofs.Beal.VariableOrbitRankHalfPower
