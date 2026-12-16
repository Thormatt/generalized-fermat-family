module

public import Proofs.Beal.VariableOrbitNearRetain
public import Proofs.Beal.VariableOrbitNearReal
public import Proofs.Beal.VariableOrbitShiftLate
import Mathlib.Tactic

/-! # The remaining rows above a power of the right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearLate
noncomputable section

open VariableOrbitNearInitial (k)
open VariableOrbitNearRoot (u)
open VariableOrbitNearRetain (Test)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitShiftLong (Short Long)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late)

variable {ε : ℝ} {K t p q : ℕ}

/-- The split into initial and remaining rows also works for a cutoff of zero. -/
theorem remaining [Fact p.Prime] [Fact q.Prime] {n : ℕ}
    (h : Range p q) (lt : p<q) (full : 2 * orderOf (q : ZMod p) = p-1)
    (ok : Initial p q n) :
    (Short p q ↔ Late p q n) ∧ (Pass p q ↔ Late p q n) := by
  have size : Long p q := Or.inr full
  have eq := VariableOrbitShiftLong.rows h size
  rw [←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd,
    VariableOrbitReverseReduction.linear h.away.odd lt ok] at eq
  exact ⟨(VariableOrbitShiftLong.reduced h size).trans eq,eq⟩

def Active (ε : ℝ) (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime),
    p%4=3 ∧ p<q ∧ Range p q ∧ Odd (orderOf (q : ZMod p)) ∧
    2 * orderOf (q : ZMod p) = p-1 ∧ Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧
    (Short p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) ∧
    (Pass p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊)

theorem active (big : 2048≤t) (lo : t^64<p) (hi : p≤2*t^64)
    (gt : t^104<q) (le : q≤2*t^104) (mod : p%4=3)
    (cmp : (q:ℝ)^(1/2-ε) ≤ ((2*k t (u K t)+1:ℕ):ℝ))
    (test : Test K t p q) : Active ε p q := by
  obtain ⟨hp,hq,odd,full,init⟩ := test
  let _ : Fact p.Prime := hp
  let _ : Fact q.Prime := hq
  have large : 7≤p := by
    have := Nat.le_self_pow (by decide : 64≠0) t
    omega
  obtain ⟨lt,slope⟩ := VariableOrbitBridgeSlope.slope t p q (by omega) lo hi gt le
  have h : Range p q := ⟨large,by omega,lt.ne,by omega,odd,fun _ => slope⟩
  have ok : Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ :=
    fun n hn => init n (hn.trans (Nat.floor_le_of_le cmp))
  exact ⟨hp,hq,mod,lt,h,odd,full,ok,remaining h lt full ok⟩

#print axioms remaining
#print axioms active

end
end Proofs.Beal.VariableOrbitNearLate
