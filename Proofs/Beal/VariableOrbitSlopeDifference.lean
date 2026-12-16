module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A polynomial and an exponential polynomial on consecutive inputs

On the polynomial side an ordinary difference decreases degree. On
the exponential side it acts as P ↦ z P(X+1) − P, whose leading term
is multiplied by z−1. Thus it can never annihilate a nonzero P.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeDifference
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] {z : K} {P Q : K[X]} {d m a : ℕ}

def slide (P : K[X]) := P.comp (X+C 1)

theorem lc (P : K[X]) : (slide P).leadingCoeff=P.leadingCoeff := by
  rw [slide,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),
    leadingCoeff_X_add_C,one_pow,mul_one]

theorem size (P : K[X]) : (slide P).natDegree=P.natDegree := by
  rw [slide,natDegree_comp,natDegree_X_add_C,mul_one]

theorem lowers (nz : slide P-P≠0) :
    (slide P-P).natDegree<P.natDegree := by
  have np : P ≠ 0 := by rintro rfl; simp [slide] at nz
  have ns : slide P ≠ 0 := by
    intro h
    have e := lc P
    rw [h,leadingCoeff_zero,eq_comm,leadingCoeff_eq_zero] at e
    exact np e
  have dg : (slide P).degree=P.degree := by
    rw [degree_eq_natDegree ns,degree_eq_natDegree np,size]
  have h := degree_sub_lt_right dg np (lc P)
  rw [degree_eq_natDegree nz,degree_eq_natDegree np] at h
  exact WithBot.coe_lt_coe.mp h

theorem survives (hz : z≠1) (eq : C z * slide P - P=0) : P=0 := by
  rw [sub_eq_zero] at eq
  have l := congrArg leadingCoeff eq
  rw [leadingCoeff_mul,lc,leadingCoeff_C] at l
  by_contra np
  exact hz (mul_right_cancel₀ (mt leadingCoeff_eq_zero.mp np) (l.trans (one_mul _).symm))

theorem separate (nz : z≠0) (hz : z≠1) (small : P.natDegree<d)
    (bound : Q≠0 → Q.natDegree<m)
    (distinct : Function.Injective (fun i : Fin d => ((a+i.val:ℕ):K)))
    (eq : ∀ i : ℕ, a ≤ i → i < a+d+m → z^i*P.eval (i:K)=Q.eval (i:K)) :
    P=0 := by
  induction m generalizing P Q with
  | zero =>
    have h : Q=0 := by by_contra n; exact Nat.not_lt_zero _ (bound n)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ distinct ?_ (by simpa using small)
    intro i
    have e := eq (a+i.val) (by omega) (by omega)
    rw [h,eval_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nz)
  | succ m ih =>
    apply survives hz
    apply ih (Q:=slide Q-Q)
    · refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ small)
      exact (natDegree_C_mul_le _ _).trans_lt (by rwa [size])
    · intro nq
      have ne : Q≠0 := by rintro rfl;simp [slide] at nq
      exact (lowers nq).trans_le (Nat.le_of_lt_succ (bound ne))
    intro i lo hi
    have adj := eq (i+1) (by omega) (by omega)
    rw [pow_succ,Nat.cast_succ] at adj
    simp only [eval_sub,eval_mul,eval_C,slide,eval_comp,eval_add,eval_X]
    linear_combination adj - eq i lo (by omega)

#print axioms separate

end
end Proofs.Beal.VariableOrbitSlopeDifference
