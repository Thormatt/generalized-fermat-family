module

public import Proofs.Beal.VariableOrbitCancelJoint
import Mathlib.Tactic

/-! # Preliminary conditions in arbitrary prescribed progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairSparse
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPlaneEscape (Rare)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
open VariableOrbitShiftLong (Short)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
set_option maxHeartbeats 2100000

def Sound (ε : ℝ) (p q : ℕ) : Prop :=
  Clean p q ∧ ¬EarlyFail ε (p,q) ∧ Pass p q

theorem bound (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N) :
    Rare M N s r (fun x => ¬Sound ε x.1 x.2) := by
  have first : Rare M N s r (fun x => ¬Clean x.1 x.2) :=
    VariableOrbitPlaneThin.bound left right
  have second : Rare M N s r (EarlyFail ε) :=
    VariableOrbitPlaneFraction.bound ep left right
  have third : Rare M N s r (fun x => ¬Pass x.1 x.2) :=
    VariableOrbitCancelDensity.bound left right
  apply (first.union (second.union third)).sub
  intro x bad
  by_contra! h
  exact bad h

def OddOrder (p q : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, Odd (orderOf (q:ZMod p))

def Ready (ε : ℝ) (p q : ℕ) : Prop :=
  OddOrder p q ∧ Sound ε p q

theorem exact_test {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (sel : Ready ε p q) :
    Range p q ∧ Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧
    (VariableOrbitShiftGCD.Pass p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) ∧
    (Short p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) := by
  obtain ⟨⟨_,d⟩,c,first,⟨_,vis⟩⟩ := sel
  have h := VariableOrbitPlaneRange.range c d
  have init : Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ :=
    Classical.byContradiction fun fail => first ⟨inferInstance,inferInstance,fail⟩
  have full := (VariableOrbitPlaneRange.remaining c h init).trans (and_iff_left vis)
  refine ⟨h,init,full,Iff.trans ?_ full⟩
  have ok := (VariableOrbitUniversalCyclotomic.criterion h.away h.odd).mp vis
  rw [VariableOrbitShiftGCD.rows h,and_iff_left ok,
    ←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd]
  constructor
  · rintro ⟨g,test⟩
    exact ((VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mp test).2
  intro lin
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  exact ⟨g,(VariableOrbitUniversalPolynomial.gcd_criterion h.ne h.away.odd h.odd g).mpr ⟨hg,lin⟩⟩

#print axioms bound
#print axioms exact_test

end
end Proofs.Beal.VariableOrbitPairSparse
