module

public import Proofs.Beal.VariableOrbitSlopeHomogeneous
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Inverting a unit slope preserves both conditions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeReciprocal
open Polynomial VariableCrossBuckets VariableAwaySlope VariableSlope
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeHomogeneous (T equation)
noncomputable section
set_option maxHeartbeats 1150000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

omit hp hq in
theorem cross {t v : R} (inv : v*t=1) (hd : cyclotomic p R ∣ crossDifference q 1 t) :
    cyclotomic p R ∣ crossDifference q 1 v := by
  have e : crossDifference q 1 v = -C v^(q+1)*crossDifference q 1 t := by
    have eq : C v*C t=1 := by rw [←map_mul,inv,map_one]
    have a (y : R[X]) : 1+C v*y=C v*(C t+y) := by rw [mul_add,eq]
    have b (y : R[X]) : C v+y=C v*(1+C t*y) := by
      rw [mul_add,mul_one,←mul_assoc,eq,one_mul]
    rw [crossDifference,crossDifference,map_one,one_mul,one_mul,
      a X,a (X^q),b X,b (X^q),mul_pow,mul_pow,pow_succ (C v)]
    ring
  rw [e]
  exact dvd_mul_of_dvd_right hd _

omit hp hq in
theorem homogeneous {t v : R} (inv : v*t=1) {e : ℕ} (h : admissible p q e t) :
    admissible p q e v := by
  have a : A p q e v=v^p*A p q e t := by
    rw [A,A,mul_left_comm (v^p),mul_add (v^p),mul_one,←mul_pow,inv,one_pow,add_comm (v^p)]
  have b : B p q v=v^p*B p q t := by
    rw [B,B,←mul_pow,mul_add,mul_one,inv,add_comm v]
  rw [admissible,a,b,mul_pow,mul_pow]
  unfold admissible at h
  linear_combination (v^p)^q*v^p*h

theorem iff_zeros (ne : q≠p) (po : Odd p) {t : R} (nz : π q t≠0)
    (hd : cyclotomic p R ∣ crossDifference q 1 t) (e : ℕ) :
    (T p q e).eval (π q t)=0 ↔ (T p q e).eval ((π q t)⁻¹)=0 := by
  have unit : IsUnit t := VariableSlope.unit nz
  obtain ⟨w,rfl⟩ := unit
  let v := (↑(w⁻¹) : R)
  have inv : v*w=1 := w.inv_mul
  have z := bucket_zero ne (cross inv hd) 0
  have eq : (π q (w:R))⁻¹=π q v := by
    apply inv_eq_of_mul_eq_one_left
    rw [←map_mul,inv,map_one]
  rw [eq,←equation ne po z,←equation ne po (bucket_zero ne hd 0)]
  exact ⟨homogeneous inv,homogeneous (by rw [mul_comm,inv])⟩

#print axioms cross
#print axioms homogeneous
#print axioms iff_zeros

end
end Proofs.Beal.VariableOrbitSlopeReciprocal
