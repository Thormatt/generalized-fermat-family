module

public import Proofs.Beal.VariableSplitTameCyclic
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.Tactic

/-! # The field of motion is cyclic of order q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCyclic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] {E L : Type*} [Field E] [Field L] [Algebra E L]
  (deg : Module.finrank E L=q) (τ : Gal(L/E)) (nt : τ≠1)
include deg nt

theorem abelian : IsAbelianGalois E L ∧ orderOf τ=q := by
  let _ : FiniteDimensional E L := Module.finite_of_finrank_pos (deg.symm ▸ Fact.out (p:=q.Prime)).pos
  let _ : IsGalois E L := by
    apply IsGalois.of_fixedField_eq_bot
    apply eq_bot_iff.mpr
    intro x hx
    apply IntermediateField.mem_bot.mpr
    exact VariableSplitTameCyclic.descent deg τ nt x
      ((IntermediateField.mem_fixedField_iff _ _).mp hx τ (Subgroup.mem_top _))
  have c := (IsGalois.card_aut_eq_finrank E L).trans deg
  let _ : IsCyclic Gal(L/E) := isCyclic_of_prime_card c
  refine ⟨⟨⟩,?_⟩
  apply orderOf_eq_prime _ nt
  rw [←c]
  exact pow_card_eq_one'

#print axioms abelian

end
end Proofs.Beal.VariableOrbitRayCyclic
