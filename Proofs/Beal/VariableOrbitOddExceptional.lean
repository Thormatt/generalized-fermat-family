module

public import Proofs.Beal.VariableOrbitOddHarmonic
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Recover the integral slope from the exceptional normalized digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddExceptional
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitOddMoment (ZeroDigit)
open VariableOrbitOddHarmonic (slope last)
open VariableSlope (red red_zero unit pow_eq crossDifference)
variable {q : ℕ} [hq : Fact q.Prime] {a b A B : ℤ}
local notation "F" => ZMod q
local notation "S" => ZMod (q^2)

theorem proportional (nz : (a:F) ≠ 0) (ea : a^q-a=q*A) (eb : b^q-b=q*B)
    (z : last q a b A B = 0) : (a:S)^q*b = (b:S)^q*a := by
  rw [last,div_eq_zero_iff] at z
  have t := sub_eq_zero.mp (z.resolve_right nz)
  have y : (A:F)*b - (B:F)*a = 0 := by
    rw [←t]
    field_simp
    ring
  have w : (q:S)*((A:S)*b - (B:S)*a) = 0 := by
    rw [red_zero,map_sub,map_mul,map_mul,map_intCast,map_intCast,map_intCast,map_intCast]
    exact y
  have u := congrArg (Int.castRingHom S) ea
  have v := congrArg (Int.castRingHom S) eb
  simp only [map_sub,map_pow,map_mul,map_natCast,Int.coe_castRingHom] at u v
  linear_combination (b:S)*u - (a:S)*v + w

theorem cross (odd : Odd q) (nz : (a:F) ≠ 0) (ea : a^q-a=q*A) (eb : b^q-b=q*B)
    (z : ZeroDigit (slope q a b) (last q a b A B)) : crossDifference q a b = 0 := by
  obtain ⟨hd,hs⟩ := z
  have l := proportional nz ea eb hd
  have u : IsUnit (a:S) := unit (by rw [map_intCast];exact nz)
  have lift {t : S} (h : (b:F)=red q t) (p : t^q*(a:S)= (a:S)^q*t) : (b:S)=t := by
    have e : (b:S)^q=t^q := pow_eq (by rw [map_intCast,h])
    rw [e,p] at l
    obtain ⟨c,hc⟩ := isUnit_iff_dvd_one.mp (u.pow q)
    linear_combination c*l + ((b:S)-t)*hc
  rw [slope] at hs
  rcases hs with h|h|h
  · rw [div_eq_zero_iff] at h
    have b0 := neg_eq_zero.mp (h.resolve_right nz)
    rw [lift (t:=0) (by rw [map_zero,b0]) (by rw [zero_pow hq.out.ne_zero,zero_mul,mul_zero])]
    simp only [crossDifference,C_0,zero_mul,add_zero,zero_add,mul_pow]
    ring
  · have t := (div_eq_iff nz).mp h
    rw [lift (t:=-(a:S)) (by rw [map_neg,map_intCast];linear_combination -t)
        (by rw [odd.neg_pow,neg_mul,mul_neg])]
    have eq (x : S[X]) : C (-(a:S))+C (a:S)*x = -(C (a:S)+C (-(a:S))*x) := by
      rw [map_neg];ring
    rw [crossDifference,eq X,eq (X^q),odd.neg_pow]
    ring
  have t := (div_eq_iff nz).mp h
  rw [lift (t:=(a:S)) (by rw [map_intCast];linear_combination -t) rfl]
  exact sub_self _

#print axioms proportional
#print axioms cross

end
end Proofs.Beal.VariableOrbitOddExceptional
