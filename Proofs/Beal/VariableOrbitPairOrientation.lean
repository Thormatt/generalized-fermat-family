module

public import Proofs.Beal.VariableOrbitPairOdd
public import Proofs.Beal.VariableOrbitPairGeneral
public import Proofs.Beal.VariableOrbitPairChange
import Mathlib.Tactic

/-! # The exact limit for any left class with prescribed valuation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairOrientation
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

theorem fixed {a : ℕ} (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (pos : 0<a) (dv : 2^(a+1) ∣ M) (cls : s ≡ 1+2^a [MOD 2^(a+1)]) :
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 (1/(2:ℝ)^a)) :=
  VariableOrbitPairChange.bound ep left right (VariableOrbitPairOdd.bound left right pos dv cls)

theorem half (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (m : 4∣M) (c : s%4=3) :
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 (1/2)) := by
  simpa only [pow_one] using fixed ep left right (by decide : 0<1) m
    (show s ≡ 1+2^1 [MOD 2^(1+1)] from c)

#print axioms fixed
#print axioms half

end
end Proofs.Beal.VariableOrbitPairOrientation
