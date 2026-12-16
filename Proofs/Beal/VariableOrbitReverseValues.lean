module

public import Proofs.Beal.VariableOrbitBernoulliRational
public import Proofs.Beal.SeventeenParityValues
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-! # Nonvanishing of odd Bernoulli moments for primitive odd characters -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseValues
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset HurwitzZeta
open VariableOrbitBernoulliRational (entry)
open SeventeenParityValues (firstBernoulli odd_norm)

variable {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}

private theorem first (large : 2 < p) (prim : χ.IsPrimitive) (o : χ.Odd) :
    (∑ a : ZMod p, (entry p 1 a.val : ℂ) * χ a) ≠ 0 := by
  have eq : (∑ a : ZMod p, (entry p 1 a.val : ℂ) * χ a) = firstBernoulli χ := by
    rw [firstBernoulli, sum_div]
    apply sum_congr rfl
    intro j _
    have val (i : ℕ) : entry p 1 i = (i:ℚ) / p := by
      norm_num [entry, Polynomial.bernoulli_one, bernoulli_one]
    rw [val, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div]
  rw [eq]
  have nc : χ ≠ 1 := fun eq => χ.not_even_and_odd ⟨eq ▸ DirichletCharacter.even_one, o⟩
  have val := DirichletCharacter.LFunction_apply_one_ne_zero (inv_ne_one.mpr nc)
  have pos : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
  have ne := mul_ne_zero (Real.sqrt_pos.mpr pos).ne' (norm_ne_zero_iff.mpr val)
  rw [odd_norm (by omega) prim o] at ne
  exact norm_ne_zero_iff.mp (right_ne_zero_of_mul ne)

/-- The subtracted constant in every entry sums to zero against an odd character. -/
theorem moment {k : ℕ} (hk : k ≠ 0) (o : χ.Odd) :
    (∑ a : ZMod p, (entry p (k+1) a.val : ℂ) * χ a) =
      -DirichletCharacter.LFunction χ (-(k : ℂ)) := by
  have point (a : ZMod p) :
      (entry p (k+1) a.val : ℂ) * χ a =
        -(p : ℂ)^k * (χ a * hurwitzZeta (ZMod.toAddCircle a) (-(k : ℂ))) -
        ((p : ℂ)^k * (bernoulli (k+1) : ℂ) / (k+1)) * χ a := by
    have hp : 0 < (p : ℝ) := by exact_mod_cast NeZero.pos p
    have hx : (a.val : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast a.val_lt.le)⟩
    have cast : (((a.val : ℝ) / p : ℝ) : ℂ) = algebraMap ℚ ℂ ((a.val : ℚ) / p) := by
      simp only [Complex.ofReal_div, Complex.ofReal_natCast, eq_ratCast, Rat.cast_div,
        Rat.cast_natCast]
    rw [ZMod.toAddCircle_apply, hurwitzZeta_neg_nat hk hx, cast, Polynomial.eval_map_apply,
      entry]
    simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, eq_ratCast]
    ring
  simp_rw [point]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, o.to_fun.sum_eq_zero, mul_zero, sub_zero,
    DirichletCharacter.LFunction, ZMod.LFunction, neg_neg, Complex.cpow_natCast, neg_mul]

theorem nonzero {p n : ℕ} [Fact p.Prime] (large : 2 < p) {χ : DirichletCharacter ℂ p}
    (prim : χ.IsPrimitive) (o : χ.Odd) (odd : Odd n) :
    (∑ a : ZMod p, (entry p n a.val : ℂ) * χ a) ≠ 0 := by
  obtain ⟨k, rfl⟩ := odd
  by_cases hk : 2*k = 0
  · rw [hk, zero_add]
    exact first large prim o
  rw [moment hk o, neg_ne_zero]
  have le : (-(↑(2*k : ℕ) : ℂ)).re ≤ 0 := by simp
  rw [Ne, DirichletCharacter.LFunction_eq_zero_iff_of_re_nonpos prim le,
    DirichletCharacter.gammaFactor_eq_zero_iff_of_odd o]
  rintro ⟨⟨j, hj⟩, _⟩
  have h : 1 + 2*j = 2*k := by
    exact_mod_cast (show (1 : ℂ) + 2*j = ↑(2*k : ℕ) by linear_combination hj)
  omega

#print axioms moment
#print axioms nonzero
end
end Proofs.Beal.VariableOrbitReverseValues
