module

public import Proofs.Beal.VariableOrbitPlaneOrient
public import Proofs.Beal.VariableOrbitPlaneStrip
public import Proofs.Beal.VariableOrbitNearPacket
public import Proofs.Beal.VariableOrbitSlopeBound
import Mathlib.Tactic

/-! # Exactly one orientation of a clean pair has the required odd order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneRange
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitPlaneThin (Clean)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hp hq in
theorem swap (h : Clean p q) : Clean q p := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨b,a,c.symm,e,d,g,f⟩

omit hq in
theorem unit (ne : q%p≠1) : (q:ZMod p)≠1 := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_one] at e
  exact ne e

theorem range (h : Clean p q) (odd : Odd (orderOf (q : ZMod p))) : Range p q := by
  obtain ⟨a,b,ne,sz,_,no,_⟩ := h
  refine ⟨a,b,ne,?_,odd,fun _ => VariableOrbitSlopeBound.quadratic ne.symm
    (hp.out.odd_of_ne_two (by omega)) (hq.out.odd_of_ne_two (by omega)) sz⟩
  have n : orderOf (q : ZMod p) ≠ 1 := fun eq => unit no (orderOf_eq_one_iff.mp eq)
  obtain ⟨m,eq⟩ := odd
  omega

theorem unique (h : Clean p q) (a : p%4=3) (b : q%4=3) : Range p q ↔ ¬Range q p := by
  have iff := VariableOrbitPlaneOrient.proper h.2.2.1 a b
  exact ⟨fun pq qp => iff.mp pq.degree qp.degree,
    fun nq => range h (iff.mpr (fun oq => nq (range (swap h) oq)))⟩

theorem remaining (h : Clean p q) (r : Range p q) (ok : Initial p q k) :
    Pass p q ↔ Late p q k ∧ Shift p q := by
  rw [VariableOrbitShiftGCD.rows r,VariableOrbitBernoulliLinear.Degrees,
    and_iff_right (unit h.2.2.2.2.2.2),Late,Shift,
    VariableOrbitUniversalCyclotomic.criterion r.away r.odd]
  refine and_congr_left fun _ => and_congr_right fun _ => ⟨fun f n lo hi o =>
    f n (by omega) hi o,?_⟩
  intro f n _ hi o
  rcases le_or_gt n k with l|l
  · exact ok n l o
  exact f n l hi o

#print axioms unique
#print axioms remaining

end
end Proofs.Beal.VariableOrbitPlaneRange
