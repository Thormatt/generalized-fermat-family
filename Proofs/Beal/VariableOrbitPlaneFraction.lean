module

public import Proofs.Beal.VariableOrbitPlaneDensity
public import Proofs.Beal.VariableOrbitPlanePower
public import Proofs.Beal.VariableOrbitNearFraction
import Mathlib.Tactic

/-! # Initial Bernoulli rows below any fixed power less than one half -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneFraction
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes space)
open VariableOrbitPlaneDensity (Bad)
open VariableOrbitReverseRange (Initial)

open VariableOrbitNearFraction (EarlyFail)

theorem bound {ε : ℝ} (ep : 0 < ε) {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | EarlyFail ε x}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  obtain ⟨K,pos,lim⟩ := VariableOrbitPlanePower.threshold ep
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (VariableOrbitPlaneDensity.bound K pos left right) ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (by positivity) (by positivity)
  filter_upwards [lim] with X h
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x hx
  obtain ⟨i,hp,hq,miss⟩ := mem_filter.mp hx
  obtain ⟨pr,le,_⟩ := VariableOrbitPlaneBox.mem.mp (mem_product.mp i).2
  have small := Nat.floor_le_of_le (h x.2 le pr.pos)
  exact mem_filter.mpr ⟨i,hp,hq,fun ok => miss fun n lo odd => ok n (lo.trans small) odd⟩

#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneFraction
