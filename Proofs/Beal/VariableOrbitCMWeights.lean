module

public import Proofs.Beal.VariableOrbitCMPure
import Mathlib.Tactic

/-! # A common integral weight formula for both conductor levels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMWeights
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open Finset DirichletCharacter
open VariableAwayFields (Range residue residue_spec residue_square)
open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMSelection (selected)
open VariableOrbitParity (primitiveBernoulli oddChars)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)

open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s H)

theorem main (χ : Character (p*q)) (sel : χ ∈ selected h) :
    ((q:ℂ) - 1 - (∑ u : H p q, χ (u.val:ZMod (p*q)))) *
      (∑ u : (ZMod (p*q))ˣ, (t q u:ℂ) * χ (u:ZMod (p*q))) +
      (∑ u : (ZMod (p*q))ˣ, (s p u:ℂ) * χ (u:ZMod (p*q))) =
      ((q:ℂ)-1)*p*primitiveBernoulli χ := by
  rcases VariableOrbitCMOddConductor.cases_of_mem h sel with cond|cond
  · obtain ⟨ker,eq⟩ := VariableOrbitCMPure.small h χ cond
    rw [ker,sub_self,zero_mul,zero_add,eq]
  · obtain ⟨ker,eq⟩ := VariableOrbitCMPure.mixed χ cond
    rw [ker,sub_zero,eq,add_zero,VariableOrbitCMFloor.mixed h χ sel cond,mul_assoc]

#print axioms main

end
end Proofs.Beal.VariableOrbitCMWeights
