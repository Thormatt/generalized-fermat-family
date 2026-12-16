module

public import Proofs.Beal.VariableOrbitJacobiAxisBound
import Mathlib.Tactic

/-! # Modulo two, reflection leaves a pair of truncated squares -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseParity
open Finset VariableOrbitJacobiAxisNumerator
noncomputable section

local notation "F" => ZMod 2
variable {p s : ℕ}

private theorem even (mod : s%4 = 2) : (s : F) = 0 :=
  ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (by omega))

theorem at_zero (mod : s%4 = 2) : (piece s 0 : F) = 0 := by
  rw [piece, Nat.sub_zero, Int.cast_pow, Int.cast_natCast, even mod, zero_pow (by decide)]

private theorem pairs (k : ℕ) : ∑ i ∈ range (2*k), (i:F) = (k:F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, Nat.cast_succ, Nat.cast_mul,
      Nat.cast_ofNat, show (2:F)=0 by decide, zero_mul, add_zero, Nat.cast_succ, zero_add]

/-- Exactly s/2 of the contributing squares are odd. -/
theorem total_nat (lt : s < p) (mod : s%4 = 2) :
    ∑ i ∈ range p, (piece s i : F) = 1 := by
  have point (i : ℕ) (hi : i ∈ range s) : (piece s i : F) = (i : F) := by
    rw [piece, Int.cast_pow, Int.cast_natCast, Nat.cast_sub (mem_range.mp hi).le, even mod,
      zero_sub, neg_sq, ZMod.pow_card]
  have tail (i : ℕ) (_ : i ∈ range p) (hi : i ∉ range s) : (piece s i : F) = 0 := by
    rw [piece, Nat.sub_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hi))]
    simp
  rw [← sum_subset (range_mono lt.le) tail, sum_congr rfl point]
  exact (show s = 2*(s/2) by omega) ▸ by
    rw [pairs]
    exact ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr (by omega))

theorem total [NeZero p] (lt : s < p) (mod : s%4 = 2) :
    ∑ x : ZMod p, (piece s x.val : F) = 1 := by
  have cover : (univ : Finset (ZMod p)).image ZMod.val = range p := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr x.val_lt
    rw [card_image_of_injective _ (ZMod.val_injective p), card_univ, ZMod.card, card_range]
  rw [← sum_image (ZMod.val_injective p).injOn (f := fun i => (piece s i : F)),
    cover, total_nat lt mod]

theorem reduce [Fact p.Prime] (op : Odd p) (lt : s < p) (mod : s%4 = 2) (x : ZMod p) :
    (term (p-s) x : F) = (piece s x.val : F) + (piece s (-x).val : F) := by
  rw [← VariableOrbitJacobiAxisBound.reflect lt.le, term]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_mul, Int.cast_sub,
    even mod, op.natCast_zmod_two, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_mul]
  exact (show ∀ a b : F, b - a = a + b by decide) _ _

#print axioms total
#print axioms reduce
end
end Proofs.Beal.VariableOrbitReverseParity
