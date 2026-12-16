module

public import Proofs.Beal.VariableOrbitOddMomentParamFive
public import Proofs.Beal.VariableOrbitOddMomentParamSeven
import Mathlib.Tactic

/-! # Parameters for the two boundary classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentParams
open VariableOrbitOddMomentSmooth (Data)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentCarry (row span)
noncomputable section

variable {p q : ℕ} [hp : Fact p.Prime]

theorem exists_data (qs : q=5 ∨ q=7) (lt : q<p) (bd : p%q=1 ∨ p%q=q-1) :
    ∃ up add A H a, Data p q A H a up add := by
  rcases qs with rfl|rfl
  · exact VariableOrbitOddMomentParamFive.exists_data lt bd
  · exact VariableOrbitOddMomentParamSeven.exists_data lt bd

theorem edge [hq : Fact q.Prime] (qs : q=5 ∨ q=7) (lt : q<p)
    {A H a : ℕ} {up add : Bool} (param : Data p q A H a up add)
    {l d : ZMod q} (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (test : Test p (row (p%span q) l d)) :
    d=0 ∨ up=true ∧ add=true := by
  by_cases h : up=true ∧ add=true
  · exact Or.inr h
  left
  have m := param.pmod
  rcases qs with rfl|rfl
  · refine VariableOrbitOddMomentParamFive.terminal lt ?_ nl ne nm test
    cases up <;> cases add <;> simp [span] at h m <;> omega
  · refine VariableOrbitOddMomentParamSeven.terminal lt ?_ nl ne nm test
    cases up <;> cases add <;> simp [span] at h m <;> omega

#print axioms exists_data
#print axioms edge

end
end Proofs.Beal.VariableOrbitOddMomentParams
