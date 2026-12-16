module

public import Proofs.Beal.VariableOrbitCMFourier
public import Proofs.Beal.VariableAwayFields
public import Proofs.Beal.VariableOrbitRankInvolutions
import Mathlib.Tactic

/-! # Odd characters trivial on q-inversion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMSelection
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset VariableAwayFields
open VariableOrbitZeta (Character)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def selected (h : Range p q) : Finset (Character (p*q)) :=
  univ.filter fun χ => χ (-residue h) = 1 ∧ χ (-1) = -1

theorem mem (h : Range p q) (χ : Character (p*q)) :
    χ ∈ selected h ↔ χ (-residue h) = 1 ∧ χ (-1) = -1 := by
  simp only [selected,mem_filter,mem_univ,true_and]

#print axioms mem

end
end Proofs.Beal.VariableOrbitCMSelection
