module

public import Proofs.Beal.VariableOrbitSlopePole
public import Proofs.Beal.VariableOrbitSlopeResidue
import Mathlib.Tactic

/-! # From wrapped coefficients to a polynomial-exponential identity

In a window put n=i+pr. Multiplication by uⁱ, where u is the residue
of the slope, leaves the exponential (u²)ⁱ on just one side. The
coefficients of both numerator polynomials are independent of i.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeIdentity
open Polynomial Finset VariableOrbitSlopeRanges VariableOrbitSlopeQuotient
open VariableOrbitSlopeClear (poly clear)
open VariableCrossBuckets VariableSlope
noncomputable section
set_option maxHeartbeats 1700000

variable {p q a d c i r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

def F (p c : ℕ) (u : Q) (r : ℕ) := (-1:Q)^r*u^(p*r)*A u (r<c)
def G (p c : ℕ) (u : Q) (r : ℕ) := (-1:Q)^r*(u⁻¹)^(p*r)*B u (r<c)

omit hp in
theorem denominator (w : Window p q a d c) (lo : a ≤ i) (high : i<a+2*d) (lt : r<d) :
    (i:Q)+((p*r:ℕ):Q) ≠ 0 := by
  have before := w.lower high lt
  have middle := (w.side lo high r).1
  have pos := (w.inside lo high).1
  rw [←Nat.cast_add,Ne,ZMod.natCast_eq_zero_iff]
  intro div
  by_cases l : i+p*r<q
  · exact Nat.not_dvd_of_pos_of_lt (by omega) l div
  exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < i+p*r-q) (by omega : i+p*r-q<q)
    (Nat.dvd_sub div dvd_rfl)

variable (w : Window p q a d c) (po : Odd p) (odd : Odd q)
    {t : ZMod (q^2)} (nu : π q t ≠ 0)
include w po odd nu

omit hp in
theorem term (lo : a ≤ i) (high : i<a+2*d) (lt : r<d) :
    (π q t)^i * π q (part q t (i+p*r)) =
      -(-1:Q)^i * π q t * (((π q t)^2)^i * F p c (π q t) r - G p c (π q t) r)
        / ((i:Q)+((p*r:ℕ):Q)) := by
  have pos := (w.inside lo high).1
  obtain ⟨ne,side⟩ := w.side lo high r
  rw [formula odd t nu (by omega : 0 < i+p*r) (w.lower high lt) ne,
    Nat.cast_add,pow_add,pow_mul (-1:Q),po.neg_one_pow,pow_add,pow_add]
  have inv : (π q t)^i * ((π q t)⁻¹)^i = 1 := by rw [←mul_pow,mul_inv_cancel₀ nu,one_pow]
  rw [mul_div_assoc',←pow_mul,mul_comm 2 i,pow_mul (π q t) i 2,sq ((π q t)^i)]
  congr 1
  simp only [F,G,A,B,side]
  linear_combination (-(-1:Q)^i * π q t * (-1)^r * ((π q t)⁻¹)^(p*r) *
    (if r<c then 1 else -(π q t)^2)) * (-inv)

theorem equation (lo : a ≤ i) (high : i<a+2*d) (z : bucket p q t i=0) :
    ((π q t)^2)^i * (poly p d (F p c (π q t))).eval (i:Q) =
      (poly p d (G p c (π q t))).eval (i:Q) := by
  obtain ⟨pos,lt⟩ := w.inside lo high
  have drop := VariableOrbitSlopeResidue.zero t pos lt
    (fun _ h => w.lower high h) (w.upper lo) (fun r _ => (w.side lo high r).1) z
  apply clear (fun _ h => denominator w lo high h)
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero i
    (neg_ne_zero.mpr (one_ne_zero: (1:Q)≠0)))) nu)
  rw [mul_zero,←mul_zero ((π q t)^i),←drop,mul_sum,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [term w po odd nu lo high (mem_range.mp hr),mul_div_assoc']

theorem square (lt : p<q) (hd : cyclotomic p R ∣ crossDifference q 1 t) :
    (π q t)^2=1 := by
  refine VariableOrbitSlopePole.force lt w (f:=F p c (π q t)) (g:=G p c (π q t))
    ?_ (pow_ne_zero _ nu) (fun i lo hi => equation w po odd nu lo hi
      (bucket_zero lt.ne.symm hd i))
  simp [F,A,w.first]

#print axioms term
#print axioms equation
#print axioms square

end
end Proofs.Beal.VariableOrbitSlopeIdentity
