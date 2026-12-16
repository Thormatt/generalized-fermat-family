module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # The second moment of translates against a multiplicative subgroup

Including slope zero in the affine average cancels the off-diagonal terms exactly.
All slopes in the subgroup then make identical contributions.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseEnergy
open Finset
noncomputable section
set_option maxHeartbeats 1100000

variable {p N : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

def centered (S : Finset P) (x : P) : ℝ :=
  (if x ∈ S then 1 else 0) - (S.card : ℝ) / p

private theorem total (S : Finset P) : ∑ x, centered S x = 0 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [centered, sum_sub_distrib, sum_boole, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_div_cancel₀ _ hp]
  simp

private theorem variance (S : Finset P) :
    ∑ x, centered S x * centered S x ≤ (S.card : ℝ) := by
  have point (x : P) : centered S x * centered S x =
      (if x ∈ S then 1 - (S.card : ℝ) / p else 0) -
        centered S x * ((S.card : ℝ) / p) := by
    unfold centered
    split <;> ring
  simp_rw [point]
  rw [sum_sub_distrib, ← sum_mul, total, zero_mul, sub_zero, ← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

private theorem pair (S : Finset P) (a b : P) :
    ∑ y : P, ∑ x : P, centered S (x+y*a) * centered S (x+y*b) ≤
      if a = b then (p : ℝ) * S.card else 0 := by
  split
  next eq =>
    subst b
    have shift (y : P) : ∑ x : P, centered S (x+y*a)*centered S (x+y*a) =
        ∑ x : P, centered S x*centered S x :=
      Equiv.sum_comp (Equiv.addRight (y*a)) (fun x => centered S x * centered S x)
    simp_rw [shift]
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (variance S) (by positivity)
  next ne =>
    have shift (y : P) : ∑ x : P, centered S (x+y*a)*centered S (x+y*b) =
        ∑ x : P, centered S x*centered S (x+y*(b-a)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (y*a))
        (fun x => centered S x * centered S (x+y*(b-a)))]
      exact sum_congr rfl fun x _ => by
        change _ = centered S (x+y*a)*centered S (x+y*a+y*(b-a))
        rw [show x+y*a+y*(b-a) = x+y*b by ring]
    simp_rw [shift]
    rw [sum_comm]
    apply le_of_eq
    refine sum_eq_zero fun x _ => ?_
    rw [← mul_sum]
    let e := (Equiv.mulRight₀ (b-a) (sub_ne_zero.mpr (Ne.symm ne))).trans (Equiv.addLeft x)
    have vanish : ∑ y, centered S (x+y*(b-a)) = 0 :=
      (Equiv.sum_comp e (centered S)).trans (total S)
    rw [vanish, mul_zero]

private theorem swap (f : ℕ → P → P → ℝ) :
    ∑ y, ∑ x, ∑ i ∈ range N, f i y x = ∑ i ∈ range N, ∑ y, ∑ x, f i y x := by
  rw [sum_comm (s := range N) (t := univ)]
  exact sum_congr rfl fun y _ => sum_comm

/-- The affine second moment for any subset and any list of distinct points. -/
theorem affine (S : Finset P) (g : ℕ → P) (inj : Set.InjOn g (range N)) :
    ∑ y : P, ∑ x : P, (∑ i ∈ range N, centered S (x+y*g i))^2 ≤
      (N : ℝ) * ((p : ℝ) * S.card) := by
  let f (i j : ℕ) (y x : P) := centered S (x+y*g i) * centered S (x+y*g j)
  calc
    _ = ∑ y, ∑ x, ∑ i ∈ range N, ∑ j ∈ range N, f i j y x := by
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [sq, sum_mul]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    _ = ∑ i ∈ range N, ∑ j ∈ range N, ∑ y, ∑ x, f i j y x := by
      rw [swap (fun i y x => ∑ j ∈ range N, f i j y x)]
      exact sum_congr rfl fun i _ => swap (f i)
    _ ≤ ∑ i ∈ range N, (p : ℝ) * S.card := by
      refine sum_le_sum fun i hi => ?_
      have row (j : ℕ) (hj : j ∈ range N) :
          ∑ y, ∑ x, f i j y x ≤ if i=j then (p : ℝ)*S.card else 0 := by
        have eq : g i = g j ↔ i = j := ⟨fun h => inj hi hj h, congrArg _⟩
        simpa only [f, eq] using pair S (g i) (g j)
      exact (sum_le_sum row).trans (by simp [hi])
    _ = _ := by simp

private theorem invariant (S : Finset P) (off : 0 ∉ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) (y : P) (hy : y ∈ S) (x : P) :
    centered S (y*x) = centered S x := by
  have ny : y ≠ 0 := by rintro rfl; exact off hy
  have inj : Function.Injective (fun t : P => y*t) := (Equiv.mulLeft₀ y ny).injective
  have eq : S.image (fun t => y*t) = S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      exact mul y hy t ht
    exact (card_image_of_injective S inj).ge
  have mem : y*x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      rw [← eq] at hx
      obtain ⟨t, ht, e⟩ := mem_image.mp hx
      exact inj e ▸ ht
    exact mul y hy x
  simp only [centered, mem]

/-- Shift energy of a subgroup indicator for any list of distinct points. -/
theorem energy (S : Finset P) (one : 1 ∈ S) (off : 0 ∉ S)
    (mul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) (g : ℕ → P) (inj : Set.InjOn g (range N)) :
    ∑ x : P, (∑ i ∈ range N, centered S (x + g i))^2 ≤ (N : ℝ) * p := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ⟨1,one⟩
  apply le_of_mul_le_mul_right _ pos
  let row (y : P) := ∑ x : P, (∑ i ∈ range N, centered S (x+y*g i))^2
  have eq (y : P) (hy : y ∈ S) : row y =
      ∑ x : P, (∑ i ∈ range N, centered S (x + g i))^2 := by
    have ny : y ≠ 0 := by rintro rfl; exact off hy
    unfold row
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ y ny)
      (fun x => (∑ i ∈ range N, centered S (x+y*g i))^2)]
    simp only [Equiv.mulLeft₀_apply, ← mul_add, invariant S off mul y hy]
  rw [mul_comm _ (S.card : ℝ), ← nsmul_eq_mul, ← sum_const, mul_assoc]
  refine (le_of_eq (sum_congr rfl eq).symm).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)).trans (affine S g inj)

#print axioms affine
#print axioms energy
end
end Proofs.Beal.VariableOrbitReverseEnergy
