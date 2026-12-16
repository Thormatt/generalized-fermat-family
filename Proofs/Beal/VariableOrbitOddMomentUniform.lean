module

public import Proofs.Beal.VariableOrbitOddMomentGridUse
public import Proofs.Beal.VariableOrbitOddMomentEdge
public import Proofs.Beal.VariableOrbitOddMomentPrimes
import Mathlib.Tactic

/-! # The initial scalar-free congruence for every prime p above three, five or seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentUniform
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddReady (Cross)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem boundary (lt : q<p) (qs : q=5 ∨ q=7) (bd : p%q=1 ∨ p%q=q-1) :
    Cross p q := by
  apply VariableOrbitOddMomentEdge.slope lt (by omega)
  intro l d nl ne nm
  exact VariableOrbitOddMomentGridUse.ordinary qs lt bd nl ne nm

theorem all (lt : q<p) (qs : q=3 ∨ q=5 ∨ q=7) : Cross p q := by
  intro a b c
  rcases qs with rfl|qs
  · apply VariableOrbitOddMomentEveryThree.slope lt
  by_cases bd : p%q=1 ∨ p%q=q-1
  · apply boundary lt qs bd
  rcases qs with rfl|rfl
  · apply VariableOrbitOddMomentPrimes.five lt (by omega) (by omega)
  apply VariableOrbitOddMomentPrimes.seven lt (by omega) (by omega)

theorem uniform (lt : q<p) (lo : 2<q) (hi : q≤7) : Cross p q := by
  have h := hq.out
  apply all lt
  interval_cases q <;> norm_num at *

#print axioms boundary
#print axioms all
#print axioms uniform

end
end Proofs.Beal.VariableOrbitOddMomentUniform
