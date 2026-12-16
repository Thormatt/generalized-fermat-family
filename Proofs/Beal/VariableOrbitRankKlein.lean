module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Four tangent vectors on the Klein orbit

The first eight coordinates are the four edges used in the tangent
vectors. The last four keep the other two edges in the same label set.
The input independent family is on one sign representative per label.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankKlein
noncomputable section

open Finset
set_option maxHeartbeats 1600000

variable {I V K : Type*} [AddCommGroup I] [AddCommGroup V] [Field K] [Module K V]

def labels (a j k l : I) : Fin 12 → I :=
  ![a+j,a-j,a+k,a-k,j+l,j-l,k+l,k-l,a+l,a-l,j+k,j-k]

def Separate (x : Fin 12 → I) : Prop :=
  (∀ i, x i ≠ 0) ∧ Function.Injective x ∧ ∀ i j, x i ≠ -x j

def tangent (r : I → V) (a j k : I) : V :=
  r (a+j) + r (a-j) - (r (a+k) + r (a-k))

def orbit (r : I → V) (a j k l : I) : Fin 4 → V :=
  ![tangent r a j k, tangent r j a l, tangent r k l a, tangent r l k j]

def row (K : Type*) [Field K] : Fin 4 → Fin 12 → K :=
  ![![1,1,-1,-1,0,0,0,0,0,0,0,0],
    ![1,-1,0,0,-1,-1,0,0,0,0,0,0],
    ![0,0,-1,1,0,0,1,1,0,0,0,0],
    ![0,0,0,0,-1,1,1,-1,0,0,0,0]]

theorem gram (K : Type*) [Field K] (i j : Fin 4) :
    ∑ t, row K i t * row K j t = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [row, Fin.sum_univ_succ]

theorem expand (K : Type*) [Field K] [Module K V]
    (r : I → V) (inv : ∀ x, r (-x) = -r x) (a j k l : I) (i : Fin 4) :
    orbit r a j k l i = ∑ t, row K i t • r (labels a j k l t) := by
  have inv' (x y : I) : r (y-x) = -r (x-y) := by rw [← inv, neg_sub]
  fin_cases i <;> simp [orbit, tangent, row, labels, Fin.sum_univ_succ]
  all_goals
    try simp only [add_comm j a, add_comm k a, add_comm l k, add_comm l j,
      inv' a j, inv' a k, inv' k l, inv' j l]
    abel

theorem independent (two : (2:K) ≠ 0) (r : I → V)
    (inv : ∀ x, r (-x) = -r x) (a j k l : I)
    (basis : LinearIndependent K (fun i => r (labels a j k l i))) :
    LinearIndependent K (orbit r a j k l) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  have aux : ∀ t, (∑ j, c j * row K j t) = 0 := by
    apply Fintype.linearIndependent_iff.mp basis (fun t => ∑ j, c j * row K j t)
    simp_rw [sum_smul, mul_smul]
    rw [sum_comm]
    simp_rw [← Finset.smul_sum, ← expand K r inv a j k l]
    exact h
  have id : ∑ t, (∑ j, c j * row K j t) * row K i t = c i * 4 := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, gram]
    simp [mul_ite]
  have nz : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by ring]; exact mul_ne_zero two two
  have rel : c i * 4 = 0 := id.symm.trans (by simp [aux])
  exact (mul_eq_zero.mp rel).resolve_right nz

theorem of_separate (two : (2:K) ≠ 0) (r : I → V)
    (inv : ∀ x, r (-x) = -r x)
    (basis : ∀ x : Fin 12 → I, Separate x → LinearIndependent K (fun i => r (x i)))
    (a j k l : I) (h : Separate (labels a j k l)) :
    LinearIndependent K (orbit r a j k l) :=
  independent two r inv a j k l (basis _ h)

#print axioms gram
#print axioms expand
#print axioms independent
#print axioms of_separate

end
end Proofs.Beal.VariableOrbitRankKlein
