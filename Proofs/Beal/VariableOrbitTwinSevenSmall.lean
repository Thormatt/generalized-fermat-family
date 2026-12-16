module

public import Proofs.Beal.VariableOrbitTwinSevenPlaces
public import Proofs.Beal.VariableOrbitSweepSlope
import Mathlib.Tactic

/-! # The split arithmetic tests at conductor 791 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenSmall
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitTwinSevenBase
open VariableOrbitTwinSevenPlaces

theorem slope : VariableAwaySlope.Sound 7 113 :=
  VariableOrbitSweepSlope.sound (p:=7) (q:=113) (by decide) ⟨3,rfl⟩ odd113.out (by decide +kernel)

theorem tests (h : VariableAwayFields.Range 7 113) (odd : Odd 113) :
    VariableOrbitJacobiLinear.Certificate 113 (-1:(ZMod 7)ˣ) weights ∧
    VariableAwaySlope.Sound 7 113 ∧
    (∀ u : (ZMod 7)ˣ, VariableSplitWitt.Shift h .axis odd
      (VariableOrbitRayOrbitSum.primitive hw u.ne_zero)) ∧
    VariableOrbitTwinBright.Test 7 (16:ZMod 113) ∧
    ¬VariableScalarLift.EqualException 7 113 0 ∧
    ¬VariableScalarLift.EqualException 7 113 1 ∧
    VariableOrbitBernoulliFinite.row 7 113 (113-1) ∣ VariableOrbitUniversalAlgebra.P 7 113 :=
  ⟨base, slope, axis h odd, infinity, equal, ramified, real⟩

#print axioms slope
#print axioms tests

end
end Proofs.Beal.VariableOrbitTwinSevenSmall
