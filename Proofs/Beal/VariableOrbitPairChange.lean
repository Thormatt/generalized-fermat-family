module

public import Proofs.Beal.VariableOrbitPairSparse
public import Proofs.Beal.VariableOrbitPairRatio
public import Proofs.Beal.VariableOrbitCancelSigned
import Mathlib.Tactic

/-! # Negligible preliminary failures do not change the odd-order limit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairChange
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

theorem bound {t : ℝ} (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (lim : Tendsto (share M N s r OddOrder) atTop (𝓝 t)) :
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 t) := by
  have bad := VariableOrbitPairSparse.bound ep left right
  unfold Rare at bad
  have lower := lim.sub bad
  rw [sub_zero] at lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower lim ?_ ?_
  · refine Eventually.of_forall fun X => ?_
    unfold share
    rw [← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) (by positivity)
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le _ _))
    intro x hx
    obtain ⟨mem,odd⟩ := mem_filter.mp hx
    by_cases ok : Sound ε x.1 x.2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,odd,ok⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem,ok⟩)
  refine Eventually.of_forall fun X => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x hx
  obtain ⟨mem,odd,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,odd⟩

#print axioms bound

end
end Proofs.Beal.VariableOrbitPairChange
