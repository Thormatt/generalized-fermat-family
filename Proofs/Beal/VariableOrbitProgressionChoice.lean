module

public import Proofs.Beal.VariableOrbitProgressionCount
import Mathlib.Tactic

/-! # A lift avoiding the two ramified exceptions exists for every odd right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionChoice
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitProgressionCount (lifts count)
open VariableOrbitProgressionExceptions (reduction)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "F" => (2:R)^(q-1)

theorem pick (large : 2<q) :
    ∃ x : R, reduction q x= -1 ∧ x≠ -1 ∧ x≠ -(F^2) := by
  have lt : ({-1,-(F^2)} : Finset R).card < (lifts q).card := by
    rw [count]
    exact lt_of_le_of_lt card_le_two large
  obtain ⟨x,h,avoid⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at avoid
  exact ⟨x,(mem_filter.mp h).2,avoid⟩

#print axioms pick

end
end Proofs.Beal.VariableOrbitProgressionChoice
