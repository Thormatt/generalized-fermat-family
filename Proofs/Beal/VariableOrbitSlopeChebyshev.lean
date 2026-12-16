module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # The trace coordinate for nontrivial unit slopes

U is the shifted, monic second-kind Chebyshev sequence with U₀=0,
U₁=1, and Uₖ₊₂ = X Uₖ₊₁ − Uₖ. All identities hold over any field.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeChebyshev
open Polynomial
noncomputable section
set_option maxHeartbeats 1050000

variable {K : Type*} [Field K]

def U : ℕ → K[X]
  | 0 => 0
  | 1 => 1
  | k+2 => X*U (k+1)-U k

def trace (u : K) : K := u+u⁻¹

theorem polynomial (k : ℕ) : (U (k+1) : K[X]).Monic ∧ (U (k+1) : K[X]).natDegree=k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k hk hj =>
    have h : (U (k+1) : K[X]).natDegree < (X*U (k+1+1) : K[X]).natDegree := by
      rw [natDegree_X_mul hj.1.ne_zero,hj.2,hk.2]
      omega
    have e : (U (k+1) : K[X]).degree < (X*U (k+1+1) : K[X]).degree := by
      rw [degree_eq_natDegree hk.1.ne_zero,degree_eq_natDegree (monic_X.mul hj.1).ne_zero]
      exact WithBot.coe_lt_coe.mpr h
    rw [U,natDegree_sub_eq_left_of_natDegree_lt h,natDegree_X_mul hj.1.ne_zero,hj.2]
    exact ⟨(monic_X.mul hj.1).sub_of_left e,rfl⟩

theorem degree (k : ℕ) : (U k : K[X]).natDegree=k-1 := by
  cases k with
  | zero => simp [U]
  | succ n => exact (polynomial n).2

theorem identity {u : K} (nz : u≠0) (k : ℕ) :
    (u-u⁻¹)*(U k).eval (trace u)=u^k-(u⁻¹)^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more k hk hj =>
    rw [U,eval_sub,eval_mul,eval_X,mul_sub,mul_left_comm,hj,hk,trace]
    rw [pow_succ u (k+1),pow_succ (u⁻¹) (k+1),pow_succ u k,pow_succ (u⁻¹) k]
    linear_combination (u^k-(u⁻¹)^k) * (mul_inv_cancel₀ nz)

theorem nonzero {u : K} (nz : u≠0) (ne : u≠1) (neg : u≠ -1) : u-u⁻¹≠0 := by
  intro bad
  have h : u^2=(1:K)^2 := by
    rw [sq,sq,one_mul]
    exact (congrArg (u * ·) (sub_eq_zero.mp bad)).trans (mul_inv_cancel₀ nz)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim ne neg

#print axioms polynomial
#print axioms identity
#print axioms nonzero

end
end Proofs.Beal.VariableOrbitSlopeChebyshev
