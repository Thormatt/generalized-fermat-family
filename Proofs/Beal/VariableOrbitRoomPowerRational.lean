module

public import Proofs.Beal.VariableOrbitRoomPowerMany
public import Proofs.Beal.VariableOrbitRoomRationalCount
import Mathlib.Tactic

/-! # Separate rational characters and count other zeros only at the first layer -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerRational
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical VariableWitt
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomPowerPeriod (Avoid)
open VariableOrbitRoomRationalField (Rational)
open VariableOrbitRoomScoreOrbit (conjugate)
open VariableOrbitRoomSplitField (F O)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomScoreFourth (zeros cost layers)
open VariableOrbitRoomPowerMany (far)
open VariableOrbitCMKernel (kernel)
open VariableAwayFields (Range)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 260000

variable {p q k : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)
local notation "N" => (p*q)
local notation "D" => DirichletCharacter (O q N) N

def near (r : ℕ) :=
  #{χ : D | (q:O q N)^r ∣ eig (kernel h) χ ∧ Rational χ}

def scalar := near h 1 + near h 2 + near h 3 + near h 4

theorem split (r : ℕ) : zeros h r = near h r + far h r := by
  unfold zeros near far
  simpa only [filter_filter] using
    (card_filter_add_card_filter_not (s:=univ.filter fun χ : D =>
      (q:O q N)^r ∣ eig (kernel h) χ) Rational).symm

theorem mono {r : ℕ} (lo : 1≤r) : far h r ≤ far h 1 := by
  apply card_le_card
  intro χ m
  obtain ⟨_,hit,rat⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_univ _,dvd_trans (pow_dvd_pow _ lo) hit,rat⟩

theorem formula : cost h 4 = scalar h + (far h 1 + far h 2 + far h 3 + far h 4) := by
  rw [layers,scalar]
  simp only [sum_range_succ,sum_range_zero,zero_add,split,Nat.reduceAdd]
  omega

theorem low : scalar h + far h 1 ≤ cost h 4 := by
  rw [formula]
  omega

theorem recover (no : far h 1 = 0) : cost h 4 = scalar h := by
  rw [formula]
  have := mono h (r:=2) (by decide)
  have := mono h (r:=3) (by decide)
  have := mono h (r:=4) (by decide)
  omega

theorem test (a : Preliminary p q) (ok : Avoid k p q) (large : 3≤k) :
    cost h 4 < 4 ↔ far h 1 = 0 ∧ scalar h < 4 := by
  constructor
  · intro pass
    have lo := low h
    rcases VariableOrbitRoomPowerMany.gap h a ok 1 with e|e
    · exact ⟨e,by omega⟩
    · omega
  · rintro ⟨no,lt⟩
    rwa [recover h no]

theorem integer (a : Preliminary p q) (r : ℕ) :
    near h r = VariableOrbitRoomRationalCount.layer q (kernel h) r := by
  have tame := VariableOrbitCMRational.tame h a.cop
  rw [ZMod.card_units_eq_totient] at tame
  exact VariableOrbitRoomRationalCount.count (F q N) tame (kernel h) r

#print axioms integer
#print axioms split
#print axioms mono
#print axioms formula
#print axioms low
#print axioms recover
#print axioms test

end
end Proofs.Beal.VariableOrbitRoomPowerRational
