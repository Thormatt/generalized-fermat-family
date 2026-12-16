module

public import Proofs.Beal.VariableOrbitRankNorm
import Proofs.Beal.VariableOrbitRayOneExtend
import Mathlib.Tactic

/-! # Descent to the negative part of the fixed field

Extension from the tame fixed field is injective on q-torsion. This
transports the sign of the p-inversion to every descended q-torsion class.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankTransfer
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableClassAction
open VariableAwayFields (Range j)
open VariableOrbitRankSubfield (F θ₀ degree compat)
open VariableOrbitRankInvolutions (τ)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

local notation "extend" => ClassGroup.extendedHom (𝓞 (F E h)) (𝓞 E)
local notation "A" => {x : ClassGroup (𝓞 E) // x^q = 1 ∧
    action E (j E h) x = x⁻¹ ∧ action E (τ E h) x = x}
local notation "B" => {y : ClassGroup (𝓞 (F E h)) // y^q = 1 ∧
    action (F E h) (θ₀ E h) y = y⁻¹}

include ho in
theorem lift (x : ClassGroup (𝓞 E)) (hx : x^q = 1) (inv : action E (j E h) x = x⁻¹)
    (fix : action E (τ E h) x = x) :
    ∃ y : ClassGroup (𝓞 (F E h)), y^q = 1 ∧ action (F E h) (θ₀ E h) y = y⁻¹ ∧ extend y = x := by
  obtain ⟨y,hy,e⟩ := VariableOrbitRankNorm.lifts E h x hx fix
  refine ⟨y,hy,?_,e⟩
  have cop : q.Coprime (Module.finrank (F E h) E) := by
    rw [degree E h]
    exact ho.out.coprime_two_right
  rw [← div_eq_one]
  apply VariableTransfer.trivial_of_extension cop
  · rw [div_pow,← map_pow,inv_pow,hy,map_one,inv_one,div_self']
  · rw [map_div,VariableOrbitRayOneExtend.commute _ _ (compat E h),map_inv,e,inv,div_self']

include ho in
theorem embed : Nonempty (A ↪ B) := by
  choose f hf using fun x : A => lift E h x x.prop.1 x.prop.2.1 x.prop.2.2
  refine ⟨⟨fun x => ⟨f x,(hf x).1,(hf x).2.1⟩,fun x y e => Subtype.ext ?_⟩⟩
  have he : f x = f y := congrArg Subtype.val e
  rw [←(hf x).2.2,←(hf y).2.2,he]

include ho in
theorem card : Nat.card A ≤ Nat.card B := by
  obtain ⟨f⟩ := embed E h
  exact Nat.card_le_card_of_injective f f.injective

#print axioms lift
#print axioms embed
#print axioms card

end
end Proofs.Beal.VariableOrbitRankTransfer
