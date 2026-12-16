module

public import Proofs.Beal.VariableOrbitRankUnit
import Mathlib.Tactic

/-! # Simultaneous injection on the even virtual classes

The domain need only be a set. No choice of eigenspace decomposition
or compatible representatives for distinct classes is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankDirect
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization
open VariableClassAction (action)
open VariableAwayFields (j)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankIdeal (Represents realize)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "θ" => j E h
local notation "Cl" => ClassGroup (𝓞 E)

theorem embed (S : Set (PowerClasses q E))
    (good : ∀ c ∈ S, Virtual q c ∧ powerMap q (θ).toRingHom c = c⁻¹ ∧
      powerMap q (τ E h).toRingHom c = c) :
    Nonempty (S ↪ {x : Cl // x^q = 1 ∧ action E (θ) x = x⁻¹ ∧ action E (τ E h) x = x}) := by
  choose f hf using fun c : S => realize (good c c.prop).1
  have signs (c : S) := (good c c.prop).2
  let F (c : S) : {x : Cl // x^q = 1 ∧ action E (θ) x = x⁻¹ ∧ action E (τ E h) x = x} :=
    ⟨f c,(hf c).killed,(hf c).negative _ (signs c).1,(hf c).fixed _ (signs c).2⟩
  refine ⟨⟨F,fun a b e => Subtype.ext ?_⟩⟩
  exact VariableOrbitRankUnit.equal E h (hf a) (hf b) (signs a).1 (signs b).1
    (signs a).2 (signs b).2 (congrArg Subtype.val e)

#print axioms embed

end
end Proofs.Beal.VariableOrbitRankDirect
