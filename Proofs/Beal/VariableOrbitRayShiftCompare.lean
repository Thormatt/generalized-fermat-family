module

public import Proofs.Beal.VariableOrbitRayUnitDual
import Mathlib.Tactic

/-! # A dual real row forbids an affine doubling relation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftCompare
open Finset VariableOrbitRayUnitDual
noncomputable section
set_option maxHeartbeats 1300000

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

variable {v L : ZMod p → ZMod q} {c : ZMod q}

theorem test (dual : VariableOrbitRayUnitDual.Dual v L c) {s : P} (ns : s ≠ 0) {r b : Q}
    (eq : ∀ x : P, x ≠ 0 → v (s*x) - r*v x=b)
    (k : P) (nk : k ≠ 0) :
    ((if s=k ∨ s= -k then (1:Q) else 0) - c) -
      r*((if (1:P)=k ∨ 1= -k then (1:Q) else 0) - c) = 0 := by
  have total : ∑ x, L (x*k) = 0 :=
    (Equiv.sum_comp (Equiv.mulRight₀ k nk) L).trans dual.total
  rw [←translated dual k s nk ns,←translated dual k 1 nk one_ne_zero,
    mul_sum,←sum_sub_distrib]
  trans ∑ x, L (x*k)*b
  · apply sum_congr rfl
    intro x _
    by_cases nx : x=0
    · rw [nx,zero_mul,dual.zero,zero_mul,zero_mul,zero_mul,mul_zero,sub_zero]
    rw [←eq x nx,mul_one,mul_comm x s]
    ring
  · rw [←sum_mul,total,zero_mul]

theorem small {a b : ℕ} (pos : 0 < a) (lt : a < b) (size : a+b < p) :
    ¬ ((a:P)=b ∨ (a:P)= -(b:P)) := by
  rintro (e|e)
  · have f := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at f
    exact lt.ne f
  · have d : p ∣ a+b := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add,e,neg_add_cancel])
    exact Nat.not_dvd_of_pos_of_lt (by omega) size d

theorem impossible (dual : VariableOrbitRayUnitDual.Dual v L c) (large : 7 ≤ p) {r b : Q}
    (eq : ∀ x : P, x ≠ 0 → v (2*x) - r*v x=b) : False := by
  have a : (2:P) ≠ 0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have b' : (3:P) ≠ 0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have x := test dual a eq 2 a
  have y := test dual a eq 3 b'
  have x12 : ¬ ((1:P)=2 ∨ (1:P)= -2) := by
    simpa using small (p:=p) (a:=1) (b:=2) (by decide) (by decide) (by omega)
  have x13 : ¬ ((1:P)=3 ∨ (1:P)= -3) := by
    simpa using small (p:=p) (a:=1) (b:=3) (by decide) (by decide) (by omega)
  have x23 : ¬ ((2:P)=3 ∨ (2:P)= -3) := by
    simpa using small (p:=p) (a:=2) (b:=3) (by decide) (by decide) (by omega)
  rw [ite_eq_left (Or.inl rfl),ite_eq_right x12] at x
  rw [ite_eq_right x23,ite_eq_right x13] at y
  exact one_ne_zero (α:=Q) (by linear_combination x-y)

#print axioms test
#print axioms impossible

end
end Proofs.Beal.VariableOrbitRayShiftCompare
