module

public import Proofs.Beal.VariableOrbitReverseRange
public import Proofs.Beal.VariableOrbitOddAuxGrowing
import Mathlib.Tactic

/-! # A monotone growing number of guaranteed odd degrees -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseTail
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter
open VariableOrbitReverseRange (limit size Initial initial)
open VariableOrbitOddAuxGrowing (cutoff)
variable {p q k : ℕ} [Fact p.Prime]

def threshold (p k : ℕ) [Fact p.Prime] := limit p (2*k+1)+1

def depth (p : ℕ) [Fact p.Prime] := cutoff (fun k => threshold p k)

theorem monotone (p : ℕ) [Fact p.Prime] : Monotone (depth p) :=
  VariableOrbitOddAuxGrowing.mono _

theorem growth (p : ℕ) [Fact p.Prime] : Tendsto (depth p) atTop atTop :=
  VariableOrbitOddAuxGrowing.growth _

theorem reach (h : threshold p k ≤ q) :
    k≤depth p q ∧ limit p (2*depth p q+1)<q := by
  have b : k≤q := by
    have := size p (2*k+1)
    unfold threshold at h
    omega
  exact ⟨Nat.le_findGreatest (P:=fun i => threshold p i ≤ q) b h,
    Nat.findGreatest_spec (P:=fun i => threshold p i ≤ q) b h⟩

theorem range [Fact q.Prime] (large : 2<p) (h : threshold p k ≤ q) :
    k≤depth p q ∧ 2*depth p q+1<q ∧ Initial p q (2*depth p q+1) := by
  obtain ⟨lo,hi⟩ := reach h
  have := (size p (2*depth p q+1)).trans_lt hi
  exact ⟨lo,by omega,initial large hi⟩

#print axioms monotone
#print axioms growth
#print axioms reach
#print axioms range

end
end Proofs.Beal.VariableOrbitReverseTail
