module

public import Proofs.Beal.VariableOrbitBernoulliDifference
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # An integral factorial scale with polynomial cost in the Bernoulli degree -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeFactorial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {L n k : ℕ}

def Scaled (L k : ℕ) : Prop :=
  ∃ z : ℤ, (z:ℚ) = (k+1).factorial * bernoulli k ∧ z.natAbs ≤ L^(3*k)

theorem choose (hl : n ≤ L) (hk : k ≤ n) :
    n.choose k ≤ L^(n-k) := by
  rw [←Nat.choose_symm hk]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left hl _)

theorem lift (hl : n ≤ L) (hk : k < n) (seed : Scaled L k) :
    ∃ z : ℤ, (z:ℚ) = n.factorial * bernoulli k ∧ z.natAbs ≤ L^(2*k+n-1) := by
  obtain ⟨z,eq,hz⟩ := seed
  let j := n-(k+1)
  have he : (k+1).factorial*n.descFactorial j=n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n (k+1))
    rwa [Nat.sub_sub_self hk] at h
  refine ⟨z*n.descFactorial j,?_,?_⟩
  · push_cast
    rw [eq,mul_right_comm,←Nat.cast_mul,he]
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply (Nat.mul_le_mul hz ((n.descFactorial_le_pow j).trans (Nat.pow_le_pow_left hl _))).trans
    rw [←pow_add, show 3*k+j=2*k+n-1 by unfold j;omega]

private theorem recursion (hn : 0 < n) :
    ((n+1).factorial:ℚ)*bernoulli n =
      - ∑ k ∈ range n, ((n+1).choose k:ℚ) * ((n.factorial:ℚ) * bernoulli k) := by
  have key := sum_bernoulli (n+1)
  rw [sum_range_succ, Nat.choose_succ_self_right, ite_eq_right (by omega)] at key
  have last := eq_neg_of_add_eq_zero_right key
  rw [Nat.factorial_succ,Nat.cast_mul,mul_comm ((↑(n+1 : ℕ)):ℚ),mul_assoc,last,mul_neg,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem scaled (lt : n < L) : Scaled L n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1,by simp,by simp⟩
    have prev (i : ℕ) (hi : i ∈ range n) :
        ∃ z : ℤ, (z:ℚ) = n.factorial * bernoulli i ∧ z.natAbs ≤ L^(2*i+n-1) :=
      lift lt.le (mem_range.mp hi) (ih i (mem_range.mp hi) ((mem_range.mp hi).trans lt))
    choose! b hb bound using prev
    refine ⟨-(∑ i ∈ range n, ((n+1).choose i:ℤ)*b i),?_,?_⟩
    · rw [recursion (by omega)]
      push_cast
      congr 1
      exact sum_congr rfl (fun i hi => by rw [hb i hi])
    rw [Int.natAbs_neg]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range n, L^(3*n-1) := by
        refine sum_le_sum fun i hi => ?_
        have low := mem_range.mp hi
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        apply (Nat.mul_le_mul (choose (show n+1 ≤ L from lt) (by omega : i≤n+1))
          (bound i hi)).trans
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_range]
        exact (Nat.mul_le_mul_right _ lt.le).trans
          (by rw [←pow_succ', show 3*n-1+1=3*n by omega])

theorem integral (hl : n ≤ L) (hk : k < n) :
    ∃ z : ℤ, (z:ℚ) = n.factorial * bernoulli k ∧ z.natAbs ≤ L^(2*k+n-1) :=
  lift hl hk (scaled (hk.trans_le hl))

#print axioms choose
#print axioms lift
#print axioms scaled
#print axioms integral

end
end Proofs.Beal.VariableOrbitBridgeFactorial
