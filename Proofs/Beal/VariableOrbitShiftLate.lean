module

public import Proofs.Beal.VariableOrbitShiftPairs
public import Proofs.Beal.VariableOrbitShiftTwoLaws
public import Proofs.Beal.VariableOrbitBridgeSlope
public import Proofs.Beal.VariableOrbitReverseReduction
import Mathlib.Tactic

/-! # Exact remaining tests throughout the enlarged prime intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLate
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitShiftPairs (pairs k Good)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitShiftLong (Short Long)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitReverseReduction (Late)
open VariableOrbitReverseRange (Initial)
open VariableMultiples (Excluded)
open VariableOrbitRayAuxArtin (Laws)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "d₀" => orderOf (q:ZMod p)

theorem conditions (big : 2048≤t) (mem : (p,q) ∈ pairs t) :
    t^64 < p ∧ p ≤ 2*t^64 ∧ t^104 < q ∧ q ≤ 2*t^104 ∧ p%4=3 ∧
    p<q ∧ 2*k t+1<q ∧ Range p q ∧ Good (k t) p q := by
  obtain ⟨_,_,lo,hi,gt,le,cls,odd,full,init⟩ := VariableOrbitShiftPairs.mem.mp mem
  have large : 7≤p := by have := Nat.le_self_pow (by decide : 64≠0) t;omega
  obtain ⟨lt,slope⟩ := VariableOrbitBridgeSlope.slope t p q (by omega) lo hi gt le
  have small : 2*k t+1<q := by
    have h : t^18≤t^104 := Nat.pow_le_pow_right (by omega) (by decide)
    have := Nat.le_self_pow (by decide : 18≠0) t
    unfold k
    omega
  exact ⟨lo,hi,gt,le,cls,lt,small,
    ⟨large,by omega,lt.ne,by omega,odd,fun _ => slope⟩,odd,full,init⟩

theorem remaining (h : Range p q) (lt : p<q) (ok : Good (k t) p q) :
    (Short p q ↔ Late p q (2*k t+1)) ∧ (Pass p q ↔ Late p q (2*k t+1)) := by
  have size : Long p q := Or.inr ok.2.1
  have eq := VariableOrbitShiftLong.rows h size
  rw [←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd,
    VariableOrbitReverseReduction.linear h.away.odd lt ok.2.2] at eq
  exact ⟨(VariableOrbitShiftLong.reduced h size).trans eq,eq⟩

#print axioms conditions
#print axioms remaining

end
end Proofs.Beal.VariableOrbitShiftLate
