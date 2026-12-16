module

public import Proofs.Beal.VariableOrbitRayShiftScalar
public import Proofs.Beal.VariableScalarLift
import Mathlib.Tactic

/-! # Three exact exceptional lines in the pair of Fermat quotients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalScalar
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRayShiftScalar (fermat)
open VariableScalarLift (AxisException EqualException)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)
local notation "F" => ZMod q

theorem expansion {x : ℕ} (cop : x.Coprime q) (pos : 0<x) :
    (x:R)^(q-1) = 1+(q:R)*fermat x q := by
  have e := Nat.ModEq.pow_card_sub_one_eq_one hq.out cop
  have lt : 1≤x^(q-1) := one_le_pow₀ pos
  have dvd := (Nat.modEq_iff_dvd' lt).mp e.symm
  have h : x^(q-1)=1+q*fermat x q := by
    rw [fermat,Nat.mul_div_cancel' dvd,Nat.add_sub_of_le lt]
  simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using congrArg (fun u : ℕ => (u:R)) h

omit hq in
theorem join (a b : R) :
    (1+(q:R)*a)*(1+(q:R)*b)=1+(q:R)*(a+b) := by
  have z : (q:R)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  linear_combination a*b*z

omit hq in
theorem scale (a : R) (n : ℕ) : (1+(q:R)*a)^n=1+(q:R)*((n:R)*a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ _ n,ih,join,Nat.cast_succ,add_mul,one_mul]

theorem vanish (a : ℕ) : 1+(q:R)*a=1 ↔ (a:F)=0 := by
  rw [add_eq_left,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff,sq]
  exact mul_dvd_mul_iff_left hq.out.ne_zero

variable (ne : p≠q) (odd : Odd q)
include ne

theorem axis : AxisException p q ↔ (fermat p q:F)=0 := by
  rw [AxisException,expansion ((Nat.coprime_primes hp.out hq.out).mpr ne) hp.out.pos,vanish]

include odd

theorem ramified : EqualException p q 1 ↔
    ((p:F)-1)*fermat 2 q+(p:F)*fermat p q=0 := by
  rw [EqualException,pow_one,mul_pow,pow_right_comm (2:R),pow_right_comm (p:R),
    ←show ((2:ℕ):R)=2 from Nat.cast_two,expansion (Nat.coprime_two_left.mpr odd) (by decide),
    expansion ((Nat.coprime_primes hp.out hq.out).mpr ne) hp.out.pos,scale,scale,join,
    ←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,vanish,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub hp.out.one_le,Nat.cast_one]

omit ne in
theorem diagonal (cls : (p:F)≠1) :
    EqualException p q 0 ↔ (fermat 2 q:F)=0 := by
  rw [EqualException,pow_zero,one_pow,mul_one,pow_right_comm,←show ((2:ℕ):R)=2 from Nat.cast_two,
    expansion (Nat.coprime_two_left.mpr odd) (by decide),scale,←Nat.cast_mul,vanish,
    Nat.cast_mul,Nat.cast_sub hp.out.one_le,Nat.cast_one,mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr cls)

#print axioms axis
#print axioms ramified
#print axioms diagonal

end
end Proofs.Beal.VariableOrbitUniversalScalar
