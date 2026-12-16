module

public import Proofs.Beal.VariableOrbitPlaneFraction
import Mathlib.Tactic

/-! # Initial Bernoulli rows in both orientations on arbitrary fixed progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneMirror
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space)
open VariableOrbitNearFraction (EarlyFail)

theorem reverse (M N s r X : ℕ) (ε : ℝ) :
    #{x ∈ space M N s r X | EarlyFail ε x.swap} ≤
    #{x ∈ space N M r s X | EarlyFail ε x} := by
  refine card_le_card_of_injOn Prod.swap ?_ ?_
  · intro x hx
    obtain ⟨mem,bad⟩ := mem_filter.mp hx
    obtain ⟨p,q⟩ := mem_product.mp mem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨q,p⟩,bad⟩
  intro x _ y _ h
  simpa only [Prod.swap_swap] using congrArg Prod.swap h

theorem bound {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
    (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | EarlyFail ε x ∨ EarlyFail ε x.swap}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  have upper := (VariableOrbitPlaneFraction.bound ep left right).add
    (VariableOrbitPlaneFraction.bound ep right left)
  rw [add_zero] at upper
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ upper
  refine Eventually.of_forall fun X => ?_
  have eq : (space N M r s X).card = (space M N s r X).card := by
    rw [space,space,card_product,card_product,Nat.mul_comm]
  rw [eq,←add_div,←Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (reverse M N s r X ε) _)

#print axioms reverse
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneMirror
