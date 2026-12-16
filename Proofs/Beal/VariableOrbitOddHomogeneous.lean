module

public import Proofs.Beal.VariableOrbitOddDigit
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # Homogeneous integral representatives of both linear Frobenius digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddHomogeneous
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitOddSlopeDegree (part)

variable {q : ℕ} [hq : Fact q.Prime]

def bin (q i : ℕ) := q.choose i / q

def mixed (q : ℕ) {R : Type*} [CommRing R] (a b x y : R) :=
  ∑ i ∈ Ico 1 q, (bin q i:R) * (b*y)^i * (a*x)^(q-i)

def form (q : ℕ) {R : Type*} [CommRing R] (a b A B x y : R) :=
  A*x^q + B*y^q + mixed q a b x y

theorem expansion {R : Type*} [CommRing R] (a b x y : R) :
    (a*x+b*y)^q = a^q*x^q + b^q*y^q + (q:R)*mixed q a b x y := by
  rw [add_comm,add_pow,sum_range_succ,←sum_range_add_sum_Ico _ hq.out.one_le,sum_range_one]
  simp only [pow_zero,tsub_zero,tsub_self,one_mul,mul_one,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one]
  rw [add_right_comm,mul_pow,mul_pow,mixed,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have eq : q*bin q i = q.choose i :=
    Nat.mul_div_cancel' (hq.out.dvd_choose_self (Nat.ne_of_gt (mem_Ico.mp hi).1) (mem_Ico.mp hi).2)
  rw [←mul_assoc,←mul_assoc,←Nat.cast_mul,eq]
  ring

theorem linear {R : Type*} [CommRing R] {a b A B : R}
    (ea : a^q-a = q*A) (eb : b^q-b = q*B) (x y : R) :
    (a*x+b*y)^q-(a*x^q+b*y^q) = q*form q a b A B x y := by
  rw [expansion,form]
  linear_combination x^q*ea+y^q*eb

def diff (q : ℕ) (a b A B : ℤ) : ℤ[X] :=
  form q (C a) (C b) (C A) (C B) 1 X * (C b+C a*X^q) -
    form q (C a) (C b) (C A) (C B) X 1 * (C a+C b*X^q)

theorem cross {a b A B : ℤ} (ea : a^q-a = q*A) (eb : b^q-b = q*B) :
    part q a b - part q b a = C (q:ℤ)*diff q a b A B := by
  have ca : C a^q-C a = (q:ℤ[X])*C A := by rw [←C_pow,←map_sub,ea,map_mul,map_natCast]
  have cb : C b^q-C b = (q:ℤ[X])*C B := by rw [←C_pow,←map_sub,eb,map_mul,map_natCast]
  have l := linear ca cb 1 X
  have r := linear ca cb X 1
  simp only [mul_one,one_pow] at l r
  rw [add_comm (C a * X),add_comm (C a * X^q)] at r
  rw [part,part,diff,map_natCast]
  linear_combination (C b+C a*X^q)*l-(C a+C b*X^q)*r

theorem fermat (q : ℕ) [Fact q.Prime] (a : ℤ) : ∃ A : ℤ, a^q-a = q*A := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  rw [Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]

#print axioms expansion
#print axioms linear
#print axioms cross
#print axioms fermat

end
end Proofs.Beal.VariableOrbitOddHomogeneous
