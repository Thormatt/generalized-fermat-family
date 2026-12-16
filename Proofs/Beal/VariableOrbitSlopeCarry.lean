module

public import Proofs.Beal.VariableOrbitSlopeQuotient
public import Proofs.Beal.VariableOrbitRayShiftBinomial
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # The first Fermat digit on the ring of slopes modulo q² -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeCarry
open Polynomial
open VariableOrbitSlopeQuotient (π)
open VariableOrbitRayShiftBinomial (P expansion)
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

def carry (q : ℕ) (x : ZMod (q^2)) : ZMod (q^2) := ((x^q-x).val/q : ℕ)
def δ (q : ℕ) (x : ZMod (q^2)) : ZMod q := π q (carry q x)
def H (q : ℕ) : (ZMod q)[X] := P q X

theorem spec (x : R) : (q:R)*carry q x=x^q-x := by
  have d : q∣(x^q-x).val := by
    rw [←ZMod.natCast_eq_zero_iff]
    have e := congrArg (π q) (ZMod.natCast_zmod_val (x^q-x))
    rw [map_natCast,map_sub,map_pow,ZMod.pow_card,sub_self] at e
    exact e
  rw [carry,←Nat.cast_mul,Nat.mul_div_cancel' d,ZMod.natCast_zmod_val]

theorem read {x b : R} (e : x^q-x=(q:R)*b) : δ q x=π q b := by
  rw [δ,←sub_eq_zero,←map_sub]
  apply VariableSlope.red_zero.mp
  rw [mul_sub,spec,e,sub_self]

theorem product (x y : R) : δ q (x*y)=δ q x * π q y + π q x * δ q y := by
  have h : δ q (x*y)=π q (carry q x*y+x^q*carry q y) := by
    apply read
    rw [mul_pow,mul_add,←mul_assoc,spec,mul_left_comm (q:R) (x^q),spec]
    ring
  rw [h,map_add,map_mul,map_mul,map_pow,ZMod.pow_card]
  rfl

theorem power (x : R) (n : ℕ) : δ q (x^n)=(n:Q)*(π q x)^(n-1)*δ q x := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact (read (x:=1) (b:=0) (by simp)).trans (map_zero _)
  | succ n ih =>
    rw [pow_succ,product,map_pow,ih,Nat.cast_succ,Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ (π q x)]
      ring

theorem one_add (x : R) : δ q (1+x)=δ q x+(H q).eval (π q x) := by
  have h : δ q (1+x)=π q (carry q x+P q x) := by
    apply read
    rw [expansion,mul_add,spec]
    ring
  rw [h,map_add,H,δ]
  simp [P,map_sum,eval_finsetSum]

theorem same (x y : R) : x^q*y=y^q*x ↔ δ q x*π q y=δ q y*π q x := by
  conv_rhs => rw [δ,δ,←map_mul,←map_mul,←sub_eq_zero,←map_sub]
  change _ ↔ VariableSlope.red q (carry q x*y-carry q y*x)=0
  rw [←VariableSlope.red_zero,mul_sub,←mul_assoc,←mul_assoc,spec,spec,sub_eq_zero]
  constructor <;> intro e <;> linear_combination e

#print axioms spec
#print axioms read
#print axioms product
#print axioms power
#print axioms one_add
#print axioms same

end
end Proofs.Beal.VariableOrbitSlopeCarry
