module

public import Proofs.Beal.VariableOrbitReverseEnergy
import Mathlib.Tactic

/-! # Discrepancy of multiplicative subgroups on short arithmetic progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseDiscrepancy
open Finset VariableOrbitReverseEnergy
noncomputable section
set_option maxHeartbeats 1100000

variable {p N B : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

private theorem injective (a b : P) (ha : a ≠ 0) (short : N ≤ p) :
    Set.InjOn (fun i : ℕ => a *((i:ℕ):P)+b) (range N) := by
  intro i hi j hj eq
  have cast : (i:P) = (j:P) := mul_left_cancel₀ ha (add_right_cancel eq)
  have vals := congrArg ZMod.val cast
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le short),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le short)] at vals

/-- Shifting by one step exchanges just two endpoints of an interval. -/
private theorem move (a b : P) (S : Finset P) (N : ℕ) (j : ℕ) :
    |(∑ i ∈ range N, centered S (0 + (a*i+b))) -
      ∑ i ∈ range N, centered S (a*j + (a*i+b))| ≤ (j : ℝ) := by
  let f (i j : ℕ) := centered S (a*j + (a*i+b))
  let d (j : ℕ) := ∑ i ∈ range N, f i j
  have step (k : ℕ) : |d k - d (k+1)| ≤ 1 := by
    have eq : d (k+1) - d k = f N k - f 0 k := by
      rw [← sum_range_sub (fun i => f i k) N]
      unfold d
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        dsimp [f]
        rw [Nat.cast_succ, Nat.cast_succ]
        ring_nf
    rw [abs_sub_comm, eq]
    dsimp only [f, centered]
    rw [sub_sub_sub_cancel_right]
    split_ifs <;> norm_num
  have telescope (n : ℕ) : |d 0 - d n| ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (abs_sub_le (d 0) (d k) (d (k+1))).trans (add_le_add ih (step k))
  simpa only [d, f, Nat.cast_zero, mul_zero] using telescope j

/-- A progression of any nonzero step has discrepancy at most twice the averaging length. -/
theorem progression (a b : P) (ha : a ≠ 0)
    (short : N ≤ p) (pos : 0 < B) (small : B ≤ p) (scale : p^2 ≤ B^3)
    (S : Finset P) (one : 1 ∈ S) (off : 0 ∉ S)
    (mul : ∀ u ∈ S, ∀ v ∈ S, u*v ∈ S) :
    |(#{i ∈ range N | a *((i:ℕ):P)+b ∈ S} : ℝ) - (N:ℝ)*S.card/p| ≤ 2*(B:ℝ) := by
  let d (x : P) := ∑ i ∈ range N, centered S (x + (a*i+b))
  have total : ∑ j ∈ range B, d (a*j)^2 ≤ (B:ℝ)^3 := by
    have inj : Set.InjOn (fun j : ℕ => a*j) (range B) := by
      simpa only [add_zero] using injective a 0 ha small
    rw [← sum_image inj (f := fun x => d x ^ 2)]
    calc
      _ ≤ ∑ x : P, d x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ (N:ℝ)*p := energy S one off mul _ (injective a b ha short)
      _ ≤ (p:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast short) (by positivity)
      _ ≤ _ := by exact_mod_cast scale
  have someShift : ∃ j ∈ range B, |d (a*j)| ≤ (B:ℝ) := by
    by_contra! bad
    have lt : ∑ _ ∈ range B, (B:ℝ)^2 < ∑ j ∈ range B, d (a*j)^2 := by
      refine sum_lt_sum_of_nonempty ⟨0,mem_range.mpr pos⟩ fun j hj => ?_
      apply sq_lt_sq.mpr
      rw [abs_of_nonneg (Nat.cast_nonneg B)]
      exact bad j hj
    rw [sum_const, card_range, nsmul_eq_mul, ← pow_succ'] at lt
    exact lt.not_ge total
  obtain ⟨j,hj,bnd⟩ := someShift
  have start : (#{i ∈ range N | a *((i:ℕ):P)+b ∈ S} : ℝ) - (N:ℝ)*S.card/p = d 0 := by
    simp only [d, centered, zero_add, sum_sub_distrib, sum_boole, sum_const,
      card_range, nsmul_eq_mul, mul_div_assoc]
  rw [start]
  calc
    _ ≤ |d 0 - d (a*j)| + |d (a*j)| := by
      simpa only [sub_add_cancel] using abs_add_le (d 0 - d (a*j)) (d (a*j))
    _ ≤ (j:ℝ) + B := add_le_add (move a b S N j) bnd
    _ ≤ _ := by linarith [show (j:ℝ) < B by exact_mod_cast mem_range.mp hj]

theorem sharp (large : 2 < p) (short : N ≤ p) (pos : 0 < B) (small : B ≤ p)
    (scale : p^2 ≤ B^3) (S : Finset P) (one : 1 ∈ S) (off : 0 ∉ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    |(#{i ∈ range N | 4 *((i:ℕ):P)+2 ∈ S} : ℝ) - (N:ℝ)*S.card/p| ≤ 2*(B:ℝ) := by
  have two : (2:P) ≠ 0 := by
    have n : ((2 : ℕ) : P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) large
    simpa using n
  have four : (4:P) ≠ 0 := by
    rw [show (4:P) = 2*2 by norm_num]
    exact mul_ne_zero two two
  exact progression 4 2 four short pos small scale S one off mul

theorem bound (large : 2 < p) (short : N ≤ p) (pos : 0 < B) (small : B ≤ p)
    (scale : p^2 ≤ B^3) (S : Finset P) (one : 1 ∈ S) (off : 0 ∉ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    |(#{i ∈ range N | 4 *((i:ℕ):P)+2 ∈ S} : ℝ) - (N:ℝ)*S.card/p| ≤ 4*(B:ℝ) :=
  (sharp large short pos small scale S one off mul).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

#print axioms progression
#print axioms sharp
#print axioms bound
end
end Proofs.Beal.VariableOrbitReverseDiscrepancy
