module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Proofs.Beal.VariableOrbitBernoulliIntegral
import Mathlib.Tactic

/-! # Integral Bernoulli differences through degree q−1 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliDifference
noncomputable section

open Finset
open VariableOrbitBernoulliIntegral
variable {q n : ℕ} [Fact q.Prime]

theorem cast_ne (pos : 0 < n) (lt : n < q) : (n : ZMod q) ≠ 0 := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at e
  exact pos.ne' e

/-- Up to degree q−2 the constants themselves are q-integral. -/
theorem constant (lt : n + 1 < q) : ∃ y, Red q (_root_.bernoulli n) y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have prev : ∀ k ∈ range n, ∃ y, Red q (_root_.bernoulli k) y :=
      fun k hk => ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega)
    choose! b hb using prev
    let c : ℕ := if n + 1 = 1 then 1 else 0
    have eq : _root_.bernoulli n =
        ((c : ℚ) - ∑ k ∈ range n, ((n+1).choose k : ℚ) * _root_.bernoulli k) /
          ((n+1 : ℕ) : ℚ) := by
      have e := _root_.sum_bernoulli (n+1)
      rw [sum_range_succ, Nat.choose_succ_self_right] at e
      rw [eq_div_iff (by positivity), mul_comm, eq_sub_iff_add_eq, add_comm, e]
      simp [c, apply_ite Nat.cast]
    rw [eq]
    refine ⟨_, ((Red.natCast c).sub (Red.sum (range n)
      (g := fun k => ((n+1).choose k : ZMod q) * b k) ?_)).div
        (Red.natCast (n+1)) (cast_ne (Nat.succ_pos _) lt)⟩
    intro k hk
    exact (Red.natCast _).mul (hb k hk)

def divided (n : ℕ) (x : ℚ) : ℚ :=
  ((Polynomial.bernoulli n).eval x - _root_.bernoulli n) / n

/-- The highest Bernoulli constant cancels before any reduction. -/
theorem formula (n : ℕ) (x : ℚ) :
    divided n x = (∑ k ∈ range n, _root_.bernoulli k * (n.choose k : ℚ) * x^(n-k)) / n := by
  rw [divided, Polynomial.bernoulli, Polynomial.eval_finsetSum, sum_range_succ]
  simp only [Polynomial.eval_monomial, Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero,
    mul_one, add_sub_cancel_right]

/-- Two lifts of the same residue have equal reductions, including for n = q−1. -/
theorem same (pos : 0 < n) (lt : n < q) {x u : ℚ} {y : ZMod q}
    (hx : Red q x y) (hu : Red q u y) :
    ∃ z, Red q (divided n x) z ∧ Red q (divided n u) z := by
  have prev : ∀ k ∈ range n, ∃ z, Red q (_root_.bernoulli k) z := by
    intro k hk
    exact constant (by have := mem_range.mp hk; omega)
  choose! b hb using prev
  let z := (∑ k ∈ range n, b k * (n.choose k : ZMod q) * y^(n-k)) / (n:ZMod q)
  have go : ∀ {x : ℚ}, Red q x y → Red q (divided n x) z := by
    intro a ha
    rw [formula]
    refine Red.div (Red.sum (range n) ?_) (Red.natCast _) (cast_ne pos lt)
    intro k hk
    exact ((hb k hk).mul (Red.natCast _)).mul (ha.pow _)
  exact ⟨z, go hx, go hu⟩

#print axioms constant
#print axioms formula
#print axioms same

end
end Proofs.Beal.VariableOrbitBernoulliDifference
