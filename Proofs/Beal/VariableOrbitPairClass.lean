module

public import Proofs.Beal.VariableOrbitPairThirdReady
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # The exact preliminary density in every pair of reduced progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairClass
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

def depth (M s : ℕ) : ℕ := (M.gcd (s-1)).factorization 2

def rate (M s : ℕ) : ℝ :=
  if Odd M then 1/3 else if 2^(depth M s+1)∣M then 1/2^(depth M s) else mean (depth M s)

theorem positive (M s : ℕ) : 0 < rate M s := by
  unfold rate mean
  split_ifs <;> positivity

theorem residue (pos : 1 ≤ s) (dv : 2^a ∣ s-1) (nd : ¬2^(a+1) ∣ s-1) :
    s ≡ 1+2^a [MOD 2^(a+1)] := by
  obtain ⟨t,e⟩ := dv
  have no : ¬2∣t := by
    intro yes
    exact nd (by rw [e,pow_succ];exact Nat.mul_dvd_mul_left _ yes)
  obtain ⟨j,h⟩ := Nat.not_even_iff_odd.mp (mt Even.two_dvd no)
  rw [h,mul_add,mul_one,←mul_assoc] at e
  have f : s = 1+2^a+j*2^(a+1) := by rw [pow_succ,mul_comm j];omega
  rw [f]
  symm
  rw [Nat.modEq_add_mul_modulus_iff]

theorem limit (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (share M N s r OddOrder) atTop (𝓝 (rate M s)) := by
  rw [rate]
  split
  · rename_i odd
    exact VariableOrbitPairThird.third left right odd
  rename_i non
  have even := Nat.not_odd_iff_even.mp non
  have d2 := even.two_dvd
  have hs : s%2=1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (left.of_dvd_right d2))
  have pos : 0 < M.gcd (s-1) := Nat.gcd_pos_of_pos_left (s-1) (NeZero.pos M)
  have dp : 0<depth M s := Nat.prime_two.factorization_pos_of_dvd pos.ne'
    (Nat.dvd_gcd d2 (by omega))
  have d : 2^(depth M s) ∣ M.gcd (s-1) := Nat.ordProj_dvd _ _
  have n : ¬2^(depth M s+1) ∣ M.gcd (s-1) :=
    Nat.pow_succ_factorization_not_dvd pos.ne' Nat.prime_two
  obtain ⟨dm,ds⟩ := Nat.dvd_gcd_iff.mp d
  split
  · rename_i h
    exact VariableOrbitPairOdd.bound left right dp h
      (residue (by omega) ds fun yes => n (Nat.dvd_gcd h yes))
  rename_i h
  exact VariableOrbitPairThird.unresolved left right dp dm h
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).mpr ds).symm

theorem ready (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 (rate M s)) :=
  VariableOrbitPairChange.bound ep left right (limit left right)

#print axioms positive
#print axioms limit
#print axioms ready

end
end Proofs.Beal.VariableOrbitPairClass
