module

public import Proofs.Beal.VariableOrbitPairThird
public import Proofs.Beal.VariableOrbitPairOrientation
import Mathlib.Tactic

/-! # One third of all ordered prime pairs meet the preliminary signed criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairThirdReady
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

theorem third (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N) (odd : Odd M) :
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 (1/3)) :=
  VariableOrbitPairChange.bound ep left right (VariableOrbitPairThird.third left right odd)

theorem all (ep : 0<ε) :
    Tendsto (share 1 1 0 0 (Ready ε)) atTop (𝓝 (1/3)) :=
  third ep (by decide) (by decide) odd_one

#print axioms third
#print axioms all

end
end Proofs.Beal.VariableOrbitPairThirdReady
