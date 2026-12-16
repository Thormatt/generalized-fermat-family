module

public import Proofs.Beal.VariableOrbitRayShiftFive
public import Proofs.Beal.VariableOrbitRayShiftOrder
import Mathlib.Tactic

/-! # The transitive branch-shift criterion

Under real transitivity, below p there is exactly one exceptional
branch. In either direction a single unequal folded binomial pair
suffices outside the indicated doubling order exception.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftCriterion
open VariableCusp VariableSplitWitt VariableOrbitRayShiftFold VariableOrbitRayShiftOrbit
noncomputable section
set_option maxHeartbeats 1150000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (full : Full p q)

include full in
theorem below_iff (lt : q<p) (br : Branch) :
    Shift h br odd hw ↔ ¬ (p=5 ∧ q=3 ∧ br=.unramified) := by
  by_cases bad : p=5 ∧ q=3
  · obtain ⟨rfl,rfl⟩ := bad
    simpa only [true_and] using VariableOrbitRayShiftFive.visible h odd hw br
  · apply iff_of_true _ (fun e => bad ⟨e.1,e.2.1⟩)
    by_cases e : br=.axis
    · subst br
      exact VariableOrbitRayShiftSmall.axis h odd hw full lt
    · exact VariableOrbitRayShiftInfinity.visible h odd hw br full lt bad e

include full in
theorem below (lt : q<p) (gt : 3<q) (br : Branch) :
    Shift h br odd hw :=
  (below_iff h odd hw full lt br).mpr (fun e => gt.ne' e.2.1)

include full in
theorem all_iff (avoid : ¬q ∣ 2^orderOf (2:ZMod p)-1) :
    (∀ br, Shift h br odd hw) ↔ ¬flat p q := by
  constructor
  · intro yes nope
    exact (exact_test h odd hw full).mpr nope (yes .axis)
  · intro witness br
    have yes : Shift h .axis odd hw := by
      by_contra no
      exact witness ((exact_test h odd hw full).mp no)
    obtain ⟨n,hn⟩ := covers hw full (by decide : 0<2) h.odd
    exact VariableOrbitRayShiftOrder.by_order h odd hw hn avoid yes br

include full in
theorem test (avoid : ¬q ∣ 2^orderOf (2:ZMod p)-1) {j : ℕ} (lt : j<p)
    (unequal : row p q j % (q^2) ≠ row p q 0 % (q^2)) (br : Branch) :
    Shift h br odd hw :=
  (all_iff h odd hw full avoid).mpr (fun eq => unequal (eq j lt)) br

#print axioms below_iff
#print axioms below
#print axioms all_iff
#print axioms test
end
end Proofs.Beal.VariableOrbitRayShiftCriterion
