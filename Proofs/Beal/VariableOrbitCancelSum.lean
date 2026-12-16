module

public import Proofs.Beal.VariableOrbitCancelLowest
public import Proofs.Beal.VariableOrbitCancelDegree
import Mathlib.Tactic

/-! # A single crossed polynomial for all small pairs and all three branches -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelSum
noncomputable section

open Finset Polynomial
open VariableCusp (Branch)
open VariableOrbitCancelBase (cross)

def total (q : ℕ) [Fact q.Prime] (v : ℕ) : (ZMod q)[X] :=
  ∏ b ∈ Ico 1 (v+2), ∏ a ∈ Ico 1 b,
    cross q .axis a b * cross q .unramified a b * cross q .ramified a b

variable {q v a b : ℕ} [Fact q.Prime]

theorem ne (large : 2<q) (v : ℕ) : total q v ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun b _ => prod_ne_zero_iff.mpr fun a ha => ?_
  obtain ⟨pos,lt⟩ := mem_Ico.mp ha
  have nz (br : Branch) := VariableOrbitCancelLowest.ne large br pos lt
  exact mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _)

private theorem block (q b : ℕ) :
    ∑ a ∈ Ico 1 b, 6*q*(a+b) = 3*q*(b-1)*(3*b) := by
  cases b with
  | zero => simp
  | succ b =>
    simp only [Nat.add_sub_cancel]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_Ico_succ_top (by omega : 1≤b+1)]
      have step (a : ℕ) : 6*q*(a+(b+1+1)) = 6*q*(a+(b+1)) + 6*q := by ring
      simp_rw [step]
      rw [sum_add_distrib,ih,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel]
      ring

theorem sharp (v : ℕ) : (total q v).natDegree ≤ 3*q*v*(v+1)*(v+2) := by
  unfold total
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ b ∈ Ico 1 (v+2), ∑ a ∈ Ico 1 b, 6*q*(a+b) := by
      apply sum_le_sum
      intro b _
      apply (natDegree_prod_le ..).trans
      apply sum_le_sum
      intro a _
      have e (br : Branch) := VariableOrbitCancelDegree.bound (q:=q) (a:=a) (b:=b) br
      refine natDegree_mul_le.trans ((Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add (e _) (e _))) (e _)).trans_eq ?_)
      ring
    _ = _ := by
      simp_rw [block]
      induction v with
      | zero => simp [show Ico 1 2 = {1} from by decide]
      | succ v ih =>
        rw [show v+1+2 = v+2+1 by omega,sum_Ico_succ_top (by omega : 1≤v+2),ih,
          show v+2-1 = v+1 by omega]
        ring

theorem bound (v : ℕ) : (total q v).natDegree ≤ 12*q*(v+1)^3 := by
  apply (sharp v).trans
  ring_nf
  omega

theorem zero {K : Type*} [Field K] [Algebra (ZMod q) K] {z : K} {br : Branch}
    (pos : 0<a) (lt : a<b) (le : b≤v+1) (h : aeval z (cross q br a b) = 0) :
    aeval z (total q v) = 0 := by
  rw [total,map_prod]
  apply prod_eq_zero (mem_Ico.mpr (show 1≤b ∧ b<v+2 by omega))
  rw [map_prod]
  apply prod_eq_zero (mem_Ico.mpr (show 1≤a ∧ a<b from ⟨pos,lt⟩))
  cases br <;> simp [h]

#print axioms ne
#print axioms sharp
#print axioms bound
#print axioms zero

end
end Proofs.Beal.VariableOrbitCancelSum
