module

public import Proofs.Beal.VariableOrbitPairLimit
public import Proofs.Beal.VariableOrbitPairLift
public import Proofs.Beal.VariableOrbitPairOdd
public import Proofs.Beal.VariableOrbitPairGeneral
import Mathlib.Tactic

/-! # One third of prime pairs have odd residue order when the left modulus is odd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairThird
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

theorem levels (right : r.Coprime N) : Levels N r OddOrder := by
  intro M s a hm co pos dv cls
  exact VariableOrbitPairOdd.bound co right pos dv cls

theorem unresolved (left : s.Coprime M) (right : r.Coprime N) (pos : 0<a)
    (dv : 2^a∣M) (nd : ¬2^(a+1)∣M) (cls : s ≡ 1 [MOD 2^a]) :
    Tendsto (share M N s r OddOrder) atTop (𝓝 (mean a)) :=
  VariableOrbitPairLimit.limit (levels right) left pos dv nd cls

theorem third (left : s.Coprime M) (right : r.Coprime N) (odd : Odd M) :
    Tendsto (share M N s r OddOrder) atTop (𝓝 (1/3)) := by
  obtain ⟨t,ct,eu,low⟩ := VariableOrbitPairLift.lift (N:=N) (r:=r) OddOrder left odd
  have dv : 2^1 ∣ 2*M := by rw [pow_one];exact dvd_mul_right _ _
  have nd : ¬2^(1+1) ∣ 2*M := by
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2),pow_one]
    exact fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr h)
  have high := unresolved ct right (by decide : 0<1) dv nd (by simpa using eu)
  have eq : mean 1 = 1/3 := by norm_num [mean]
  simpa only [sub_add_cancel,zero_add,eq] using low.add high

theorem all (right : r.Coprime N) :
    Tendsto (share 1 N 0 r OddOrder) atTop (𝓝 (1/3)) :=
  third (by decide) right odd_one

#print axioms unresolved
#print axioms third
#print axioms all

end
end Proofs.Beal.VariableOrbitPairThird
