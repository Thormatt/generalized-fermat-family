module

public import Proofs.Beal.VariableOrbitPlaneJoint
import Mathlib.Tactic

/-! # The remaining tests in the unique orientation of a prime pair -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneSigned
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
open VariableOrbitPlaneJoint (Ready Chosen)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)

def Test (ε : ℝ) (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Odd (orderOf (q:ZMod p)) ∧
    Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧ Shift p q

def Hit (ε : ℝ) (x : ℕ × ℕ) : Prop :=
  Test ε x.1 x.2 ∨ Test ε x.2 x.1

def Success (p q : ℕ) : Prop :=
  (Excluded p q ∧ Divisible p q) ∨ (Excluded q p ∧ Divisible q p)

theorem apply_test {p q : ℕ} (laws : Laws) (sel : Ready ε p q)
    (hit : Hit ε (p,q)) : Excluded p q ∧ Divisible p q := by
  obtain ⟨hp,hq,c,h,no,_,_,eq⟩ := sel
  let _ : Fact p.Prime := hp
  let _ : Fact q.Prime := hq
  rcases hit with ⟨_,_,_,ok⟩|⟨_,_,odd,_⟩
  · have ex : Excluded p q := VariableOrbitShiftTwoLaws.integer laws h (eq.mpr ok)
    refine ⟨ex,?_⟩
    intro A W C x y z a b d sig e
    exact VariableMultiples.multiples ex (hp.out.odd_of_ne_two h.away.odd.ne') a b d sig e
  exact False.elim (no (VariableOrbitPlaneRange.range (VariableOrbitPlaneRange.swap c) odd))

theorem exclude {p q : ℕ} (laws : Laws) (sel : Chosen ε (p,q))
    (hit : Hit ε (p,q)) : Success p q := by
  rcases sel with sel|sel
  · exact Or.inl (apply_test laws sel hit)
  exact Or.inr (apply_test laws sel (Or.symm hit))

#print axioms apply_test
#print axioms exclude

end
end Proofs.Beal.VariableOrbitPlaneSigned
