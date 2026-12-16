module

public import Proofs.Beal.VariableOrbitRoomPowerRational
public import Proofs.Beal.VariableOrbitRoomScoreFamily
import Mathlib.Tactic

/-! # A weighted test separating rational and high-dimensional obstructions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPowerCharge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableAwayFields (Range)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomPowerPeriod (Avoid)
open VariableOrbitRoomPowerRational (scalar)
open VariableOrbitRoomPowerMany (far gap)
open VariableOrbitRoomRealDefect (score zero_iff)
open VariableOrbitRoomScoreFamily (Pass)
open VariableOrbitRoomPowerGap (pool)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
variable {p q k L X : ℕ}
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000

def bulk (p q : ℕ) : ℕ :=
  if _hp : Fact p.Prime then
    if _hq : Fact q.Prime then
      if h : Range p q then score p q + far h 1 else 0
    else 0
  else 0

def rational (p q : ℕ) : ℕ :=
  if _hp : Fact p.Prime then
    if _hq : Fact q.Prime then
      if h : Range p q then scalar h else 4
    else 4
  else 4

def charge (k p q : ℕ) := 4*bulk p q + (k+1)*rational p q

theorem formula [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q) :
    bulk p q = score p q + far h 1 ∧ rational p q = scalar h := by
  rw [bulk,rational,dite_eq_left hp,dite_eq_left hp,dite_eq_left hq,dite_eq_left hq,
      dite_eq_left h,dite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem separate [Fact p.Prime] [Fact q.Prime] (a : Preliminary p q)
    (ok : Avoid k p q) (large : 3≤k) :
    Pass p q ↔ bulk p q = 0 ∧ rational p q < 4 := by
  rw [VariableOrbitRoomScoreFamily.pass a,
    VariableOrbitRoomScoreFourth.criterion a.h a.cop,not_le,
    VariableOrbitRoomPowerRational.test a.h a ok large,
    (formula a.h).1,(formula a.h).2,Nat.add_eq_zero_iff,zero_iff,and_assoc]

theorem jump [Fact p.Prime] [Fact q.Prime] (a : Preliminary p q) (ok : Avoid k p q) :
    bulk p q = 0 ∨ k < bulk p q := by
  rw [(formula a.h).1]
  by_cases re : row p q (q-1) ∣ P p q
  · rw [(zero_iff p q).mpr re,zero_add]
    exact gap a.h a ok 1
  exact Or.inr (lt_of_lt_of_le (VariableOrbitRoomRealGap.large a ok re)
    (Nat.le_add_right _ _))

theorem check [Fact p.Prime] [Fact q.Prime] (a : Preliminary p q) (ok : Avoid k p q)
    (large : 3≤k) : charge k p q < 4*(k+1) ↔ Pass p q := by
  rw [separate a ok large,charge]
  rcases jump a ok with z|b
  · rw [z,mul_zero,zero_add,mul_comm 4, mul_lt_mul_iff_right₀ (Nat.succ_pos _)]
    simp
  · omega

theorem exact_test (large : 3≤k) (hx : (p,q) ∈ pool k L X) :
    charge k p q < 4*(k+1) ↔ Pass p q := by
  obtain ⟨m,h⟩ := VariableOrbitRoomPowerGap.mem hx
  obtain ⟨_,_,_,a,_⟩ := VariableOrbitBTIndex.mem m
  exact check a (VariableOrbitRoomPowerPeriod.of_good a h) large

def mass (k L X : ℕ) := ∑ x ∈ pool k L X, charge k x.1 x.2
def accepted (k L X : ℕ) := {x ∈ pool k L X | Pass x.1 x.2}

theorem cover (large : 3≤k) (L X : ℕ) :
    4*(k+1)*(pool k L X).card ≤ mass k L X + 4*(k+1)*(accepted k L X).card := by
  have eq (S : Finset (ℕ × ℕ)) : 4*(k+1)*S.card = ∑ _ ∈ S, 4*(k+1) := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [eq,eq,mass,accepted,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨p,q⟩ hx
  split
  · omega
  next no => exact (not_lt.mp ((exact_test large hx).not.mpr no)).trans (Nat.le_add_right _ _)

#print axioms formula
#print axioms separate
#print axioms jump
#print axioms check
#print axioms exact_test
#print axioms cover

end
end Proofs.Beal.VariableOrbitRoomPowerCharge
