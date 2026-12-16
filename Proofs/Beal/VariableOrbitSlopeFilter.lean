module

public import Proofs.Beal.VariableOrbitSlopeReciprocal
public import Proofs.Beal.VariableOrbitSlopeSymmetric
public import Proofs.Beal.VariableOrbitSlopeExact
import Mathlib.Tactic

/-! # Intersecting the cross traces with the two homogeneous tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeFilter
open Polynomial VariableCrossBuckets VariableAwaySlope VariableSlope
open VariableOrbitSlopeChebyshev (U trace)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCommon (common)
open VariableOrbitSlopeHomogeneous (T equation)
open VariableOrbitSlopeReciprocal (iff_zeros)
noncomputable section
set_option maxHeartbeats 1150000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

def cut (p q e : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  VariableOrbitSlopeSymmetric.norm (T p q e) % U ((q-1)/2)

def both (p q : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  (cut p q 0 * cut p q 1) % U ((q-1)/2)

def combined (p q : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  gcd (common p q) (both p q)

omit hp in
theorem small (p : ℕ) (big : 5≤q) : (both p q).natDegree≤(q-5)/2 := by
  have sz := VariableOrbitSlopeChebyshev.degree (K:=Q) ((q-1)/2)
  unfold both
  have h := Polynomial.natDegree_mod_lt (cut p q 0 * cut p q 1)
    (q:=U ((q-1)/2)) (by rw [sz];omega)
  omega

theorem reduced {x : Q} (hx : (U ((q-1)/2)).eval x=0) (f : Q[X]) :
    (f % U ((q-1)/2)).eval x=f.eval x := by
  have h := congrArg (Polynomial.eval x) (EuclideanDomain.mod_add_div f (U ((q-1)/2)))
  rwa [eval_add,eval_mul,hx,zero_mul,add_zero] at h

theorem selects (ne : q≠p) (po : Odd p) {t : R} (nz : π q t≠0)
    (hd : cyclotomic p R ∣ crossDifference q 1 t)
    (hx : (U ((q-1)/2)).eval (trace (π q t))=0) (e : ℕ) :
    (cut p q e).eval (trace (π q t))=0 ↔ admissible p q e t := by
  rw [cut,reduced hx,VariableOrbitSlopeSymmetric.formula nz,mul_eq_zero,
    ←iff_zeros ne po nz hd,or_self,equation ne po (bucket_zero ne hd 0)]

theorem either (ne : q≠p) (po : Odd p) {t : R} (nz : π q t≠0)
    (hd : cyclotomic p R ∣ crossDifference q 1 t)
    (hx : (U ((q-1)/2)).eval (trace (π q t))=0) :
    (both p q).eval (trace (π q t))=0 ↔ admissible p q 0 t ∨ admissible p q 1 t := by
  rw [both,reduced hx,eval_mul,mul_eq_zero,selects ne po nz hd hx,selects ne po nz hd hx]

omit hp in
theorem root (p : ℕ) (x : Q) :
    (combined p q).eval x=0 ↔ (common p q).eval x=0 ∧ (both p q).eval x=0 := by
  change IsRoot _ x ↔ IsRoot _ x ∧ IsRoot _ x
  simp only [combined,←dvd_iff_isRoot,dvd_gcd_iff]

#print axioms small
#print axioms reduced
#print axioms selects
#print axioms either
#print axioms root

end
end Proofs.Beal.VariableOrbitSlopeFilter
