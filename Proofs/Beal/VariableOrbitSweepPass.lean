module

public import Proofs.Beal.VariableOrbitShiftTwoLaws
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # The exact shifted-test range of an existing composite certificate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepPass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitProgressionFamily (Linear)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem linear (h : Tests p q) : Linear p q :=
  ⟨h.weights,h.common.digits,fun _ => h.common.table⟩

theorem odd (h : Tests p q) : Odd (orderOf (q:ZMod p)) := by
  obtain ⟨_,w⟩ := h.weights
  have ne := h.common.range.ne.symm
  exact (VariableOrbitJacobiAxisClassify.necessary ne rfl
    ((VariableOrbitJacobiAxisTest.criterion ne h.common.odd rfl w).mpr h.axis)).1

theorem convert (h : Tests p q) (r : Range p q) : Pass p q :=
  (VariableOrbitShiftGCD.exact_test r).mpr ⟨r,linear h,h.common.visible⟩

theorem pass (h : Tests p q) (left : 7≤p) (right : 7≤q) (ne : (q:ZMod p)≠1) :
    Range p q ∧ Pass p q := by
  have pos := VariableOrbitJacobiFamily.positive h.common.range
  have ns : 1 < orderOf (q:ZMod p) :=
    lt_of_le_of_ne pos (Ne.symm (mt orderOf_eq_one_iff.mp ne))
  have r : Range p q :=
    ⟨left,right,h.common.range.ne.symm,ns,odd h,h.common.slope⟩
  exact ⟨r,convert h r⟩

theorem criterion (h : Tests p q) :
    Range p q ∧ Pass p q ↔ 7≤p ∧ 7≤q ∧ (q:ZMod p)≠1 := by
  constructor
  · rintro ⟨r,_⟩
    exact ⟨r.left,r.right,fun e => r.nonsplit.ne (orderOf_eq_one_iff.mpr e).symm⟩
  · rintro ⟨l,r,n⟩
    exact pass h l r n

theorem integer (laws : VariableOrbitRayAuxArtin.Laws) (h : Tests p q)
    (left : 7≤p) (right : 7≤q) (ne : (q:ZMod p)≠1) : Excluded p q :=
  let s := pass h left right ne
  VariableOrbitShiftTwoLaws.integer laws s.1 s.2

#print axioms convert
#print axioms criterion
#print axioms integer

end
end Proofs.Beal.VariableOrbitSweepPass
