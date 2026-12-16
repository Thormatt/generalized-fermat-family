module

public import Proofs.Beal.VariableOrbitPairClass
public import Proofs.Beal.VariableOrbitPairJoint
import Mathlib.Tactic

/-! # A signed infinite family follows if the remaining loss is smaller than the explicit density -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairThirdSigned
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
open VariableOrbitPairRatio (share)
open VariableOrbitPairSparse (Sound OddOrder Ready)
open VariableOrbitCancelSigned (Last)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)
open VariableOrbitPairLimit (mean Levels)
variable {a : ℕ}
open VariableOrbitPairClass (rate)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitNearRoot (u)

def Loss (ε : ℝ) (p q : ℕ) : Prop := OddOrder p q ∧ ¬ Last ε p q

theorem upper (ε : ℝ) (M N s r X : ℕ) :
    share M N s r OddOrder X ≤ share M N s r (Last ε) X + share M N s r (Loss ε) X := by
  unfold share
  rw [←add_div,←Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨mem,ord⟩ := mem_filter.mp hx
  by_cases h : Last ε x.1 x.2
  · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem,ord,h⟩)

theorem suffices_loss (left : s.Coprime M) (right : r.Coprime N) {t : ℝ}
    (less : t < rate M s)
    (loss : ∃ᶠ X : ℕ in atTop, share M N s r (Loss ε) X ≤ t) :
    ¬ Rare M N s r (fun x => Last ε x.1 x.2) := by
  intro zero
  have z : Tendsto (share M N s r (Last ε)) atTop (𝓝 0) := zero
  have hi := (VariableOrbitPairClass.limit left right).sub z
  rw [sub_zero] at hi
  obtain ⟨X,a,b⟩ := (loss.and_eventually (hi.eventually (lt_mem_nhds less))).exists
  exact b.not_ge ((sub_le_iff_le_add'.mpr (upper ε M N s r X)).trans a)

theorem unbounded (laws : Laws) (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    {t : ℝ} (less : t < rate M s)
    (loss : ∃ᶠ X : ℕ in atTop, share M N s r (Loss ε) X ≤ t)
    (n : ℕ) : ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Excluded p q ∧ Divisible p q :=
  VariableOrbitPairGeneral.unbounded laws ep left right (suffices_loss left right less loss) n

#print axioms unbounded

end
end Proofs.Beal.VariableOrbitPairThirdSigned
