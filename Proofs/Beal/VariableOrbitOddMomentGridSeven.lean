module

public import Proofs.Beal.VariableOrbitOddMomentGridTest
import Mathlib.Tactic

/-! # The ordinary cut grid at 7 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridSeven
open VariableOrbitOddMomentGridTest
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem checked (up add : Bool) (l d : ℕ) (lo : 2≤l) (hi : l<7-1)
    (bd : d<7) (edge : d=0 ∨ up=true ∧ add=true) :
    test 7 up add l d = true := by
  cases up <;> cases add
  · have h : d=0 := by simpa using edge
    subst d
    interval_cases l <;> decide +kernel
  · have h : d=0 := by simpa using edge
    subst d
    interval_cases l <;> decide +kernel
  · have h : d=0 := by simpa using edge
    subst d
    interval_cases l <;> decide +kernel
  · interval_cases l <;> interval_cases d <;> decide +kernel

#print axioms checked

end Proofs.Beal.VariableOrbitOddMomentGridSeven
