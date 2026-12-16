module

public import Proofs.Beal.VariableOrbitNearClasses
import Mathlib.Tactic

/-! # Relative density one in every fixed reduced progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearTypical
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u)
open VariableOrbitShiftBoxes (box)
open VariableOrbitMassPairs (Good)

theorem bound (K : ℕ) (pos : 0<K) {M s : ℕ} [NeZero M] (co : s.Coprime M) :
    Tendsto (fun t : ℕ =>
      (#{p ∈ box M s (t^64) | ¬Good p (u K t)}:ℝ) / (box M s (t^64)).card) atTop (𝓝 0) := by
  have upper : Tendsto (fun t : ℕ =>
      (10*(2*(K:ℝ))^4*M.totient)/Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · exact Eventually.of_forall fun t => div_nonneg (by positivity) (by positivity)
  filter_upwards [VariableOrbitNearClasses.rate K pos co, VariableOrbitShiftBoxes.bound co 63,
    eventually_gt_atTop 1] with t bad many tp
  have size : 0 < (box M s (t^64)).card := lt_of_lt_of_le (by positivity : 0<t^63) many
  have lp : 0 < Real.log t := Real.log_pos (by exact_mod_cast tp)
  exact (div_le_div_iff₀ (by exact_mod_cast size) lp).mpr bad

#print axioms bound

end
end Proofs.Beal.VariableOrbitNearTypical
