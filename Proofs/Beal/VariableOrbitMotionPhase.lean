module

public import Proofs.Beal.VariableOrbitMotionEndpoint
public import Proofs.Beal.VariableOrbitLastCriterion
import Mathlib.Tactic

/-! # Test the two phases with the unmodified local characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionPhase
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitLastPreimage (active offset)

variable {G : Type*} [CommGroup G] (φ : G →* G) (q g l m : ℕ) (last : Bool)
    {a t : G}

theorem direction (ht : φ t=t) : φ (active q g l last t)=active q g l last t := by
  unfold active
  split
  · exact ht
  · exact map_one _

theorem final : φ (offset m true a)=offset m true a ↔ φ a=a := by
  simp only [offset,ite_true,map_zpow]
  rcases Nat.even_or_odd m with h|h
  · rw [h.neg_one_pow,zpow_one,zpow_one]
  · rw [h.neg_one_pow,zpow_neg_one,zpow_neg_one,inv_inj]

theorem test :
    φ (offset m last a)=offset m last a ↔ (last=true → φ a=a) := by
  cases last
  · simp [offset]
  · simp only [final,forall_const]

#print axioms direction
#print axioms test

end
end Proofs.Beal.VariableOrbitMotionPhase
