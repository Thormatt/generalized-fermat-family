module

public import Proofs.Beal.VariableOrbitNearReal
public import Proofs.Beal.VariableOrbitNearDensity
import Mathlib.Tactic

/-! # The exceptional proportion at each fixed degree exponent below one half -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearFraction
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearDensity (space)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
open VariableOrbitReverseRange (Initial)

def EarlyFail (ε : ℝ) (x : ℕ × ℕ) : Prop :=
  ∃ (_ : Fact x.1.Prime) (_ : Fact x.2.Prime), ¬ Initial x.1 x.2 ⌊(x.2:ℝ)^(1/2-ε)⌋₊

theorem bound (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun t => (#{x ∈ space M N s r t | EarlyFail ε x}:ℝ) /
      (space M N s r t).card) atTop (𝓝 0) := by
  obtain ⟨K,pos,cmp⟩ := VariableOrbitNearReal.threshold ep
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    (VariableOrbitNearDensity.bound K pos left right)
  filter_upwards [cmp] with t h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨mem,hp,hq,bad⟩ := mem_filter.mp hx
  obtain ⟨gt,le⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp (mem_product.mp mem).2).1).1
  exact mem_filter.mpr ⟨mem,hp,hq,fun init =>
    bad (fun n hn => init n (hn.trans (Nat.floor_le_of_le (h _ gt le))))⟩

#print axioms bound

end
end Proofs.Beal.VariableOrbitNearFraction
