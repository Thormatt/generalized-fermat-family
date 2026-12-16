module

public import Proofs.Beal.VariableOrbitRayAxisOrbit
import Mathlib.Tactic

/-! # A Laurent polynomial for the axis profile in characteristic q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisPolynomial
open Finset
open VariableOrbitRayWildAxis (delta ray map_delta)
open VariableOrbitRayAxisOrbit (target)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {q : ℕ} {K : Type*} [Field K]

def squares (n : ℕ) (x : K) : K := ∑ i ∈ range n, (i:K)^2*x^i

theorem partial_sum (n : ℕ) (x : K) :
    (1-x)^3*squares n x =
      x*(1+x)*(1-x^n)-x^n*((n:K)^2*(1-x)^2+2*n*x*(1-x)) := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [squares,sum_range_succ,mul_add,←squares,ih,Nat.cast_succ,pow_succ]
    ring

theorem finite (q : ℕ) [CharP K q] {x : K} (h : x≠1) :
    squares q x = x*(1+x)*(1-x^q)/(1-x)^3 := by
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))).mpr
  rw [mul_comm,partial_sum,CharP.cast_eq_zero K q]
  ring

theorem formula (q : ℕ) [hq : Fact q.Prime] [CharP K q] {x : K} (nz : x≠0) :
    target q x = squares q (x⁻¹)-squares q x := by
  by_cases h : x=1
  · simp [h,target,ray]
  have lo : x-1≠0 := sub_ne_zero.mpr h
  have hi : 1-x≠0 := sub_ne_zero.mpr (Ne.symm h)
  have d : delta x≠0 := by
    have e : delta x = -(1-x)^2/x := by rw [delta];field_simp;ring
    rw [e]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hi)) nz
  have step : delta x^q=delta (x^q) := map_delta (frobenius K q) x
  rw [target,ray]
  apply mul_left_cancel₀ d
  rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hq.out.one_lt.le,step,
    finite q (inv_ne_one.mpr h),finite q h,inv_pow,delta,delta]
  have u : 1-x⁻¹=(x-1)/x := by field_simp
  rw [u]
  field_simp
  ring

#print axioms partial_sum
#print axioms finite
#print axioms formula
end
end Proofs.Beal.VariableOrbitJacobiAxisPolynomial
