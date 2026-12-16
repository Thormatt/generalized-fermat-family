module

public import Proofs.Beal.VariableOrbitSlopeFermat
import Mathlib.Tactic

/-! # Homogeneous sum constraints over the residue field

The polynomial is the determinant of the two digit and residue pairs.
Neither entry needs to be invertible.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeHomogeneous
open Polynomial VariableCrossBuckets VariableAwaySlope
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCarry (δ H power one_add product same)
open VariableOrbitSlopeFermat (D digit)
noncomputable section
set_option maxHeartbeats 1250000

def Ω (p q e : ℕ) : ZMod (q^2) := ((p:ZMod (q^2))^((q-1)*e))^p

def left (p q e : ℕ) : (ZMod q)[X] :=
  C (δ q (Ω p q e)) * (1+X^p) +
    ((p:(ZMod q)[X])*X^(p-1)*D p q + (H q).comp (X^p))

def right (p q : ℕ) : (ZMod q)[X] :=
  (p:(ZMod q)[X])*(1+X)^(p-1)*(D p q+H q)

def T (p q e : ℕ) : (ZMod q)[X] :=
  left p q e*(1+X)^p - right p q*(1+X^p)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

theorem reduce (ne : q≠p) (e : ℕ) : π q (Ω p q e)=1 := by
  have n : (p:Q)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq.out hp.out]
    exact ne
  rw [Ω,map_pow,map_pow,map_natCast,pow_mul,ZMod.pow_card_sub_one_eq_one n,one_pow,one_pow]

theorem left_eval (ne : q≠p) (po : Odd p) {t : R} (z : bucket p q t 0=0) (e : ℕ) :
    (left p q e).eval (π q t)=δ q (A p q e t) := by
  change _=δ q (Ω p q e*(1+t^p))
  rw [product,reduce ne,map_add,map_one,map_pow,one_mul,one_add,power,map_pow,digit ne po z]
  simp only [left,eval_add,eval_mul,eval_C,eval_one,eval_pow,eval_X,eval_natCast,eval_comp]

theorem right_eval (ne : q≠p) (po : Odd p) {t : R} (z : bucket p q t 0=0) :
    (right p q).eval (π q t)=δ q (B p q t) := by
  rw [B,power,map_add,map_one,one_add,digit ne po z]
  simp only [right,eval_add,eval_mul,eval_one,eval_pow,eval_X,eval_natCast]

theorem equation (ne : q≠p) (po : Odd p) {t : R} (z : bucket p q t 0=0) (e : ℕ) :
    admissible p q e t ↔ (T p q e).eval (π q t)=0 := by
  have a : π q (A p q e t)=1+(π q t)^p := by
    change π q (Ω p q e*(1+t^p))=_
    rw [map_mul,reduce ne,one_mul,map_add,map_one,map_pow]
  have b : π q (B p q t)=(1+π q t)^p := by rw [B,map_pow,map_add,map_one]
  rw [admissible,same,a,b,T,eval_sub,sub_eq_zero,eval_mul,eval_mul,
    left_eval ne po z,right_eval ne po z]
  simp only [eval_add,eval_one,eval_pow,eval_X]

#print axioms reduce
#print axioms left_eval
#print axioms right_eval
#print axioms equation

end
end Proofs.Beal.VariableOrbitSlopeHomogeneous
