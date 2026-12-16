module

public import Proofs.Beal.VariableOrbitBernoulliDifference
import Mathlib.Tactic

/-! # Reduction of divided Bernoulli values by negative integer lifts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliReduction
noncomputable section

open Finset
open VariableOrbitBernoulliIntegral
open VariableOrbitBernoulliDifference
variable {q n : ℕ} [Fact q.Prime]

/-- Translate the finite difference one step toward zero. -/
theorem step (pos : 0 < n) (x : ℚ) :
    divided n (1+x) = divided n x + x^(n-1) := by
  rw [divided, divided, Polynomial.bernoulli_eval_one_add]
  have hn : (n:ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem negative (pos : 0 < n) (t : ℕ) :
    divided n (-(t:ℚ)) = -(∑ k ∈ Ico 1 (t+1), (-(k:ℚ))^(n-1)) := by
  induction t with
  | zero => simp [divided, Polynomial.bernoulli_eval_zero]
  | succ t ih =>
    have e := step pos (-((t+1 : ℕ):ℚ))
    rw [show 1 + -((t+1 : ℕ):ℚ) = -(t:ℚ) by push_cast; ring, ih] at e
    rw [sum_Ico_succ_top (by omega : 1 ≤ t+1), neg_add]
    exact (eq_sub_of_add_eq e.symm).trans (by rw [sub_eq_add_neg])

/-- No reduction of the Bernoulli constant in degree q−1 is required. -/
theorem reduce (pos : 0 < n) (lt : n < q) {x : ℚ} {y : ZMod q} (hx : Red q x y) :
    Red q (((Polynomial.bernoulli n).eval x - _root_.bernoulli n) / (n:ℚ))
      (-(∑ k ∈ Ico 1 ((-y).val+1), (-(k:ZMod q))^(n-1))) := by
  have hy : Red q (-((-y).val:ℚ)) y := by
    simpa only [ZMod.natCast_zmod_val, neg_neg] using (Red.natCast (q := q) (-y).val).neg
  obtain ⟨z,ha,hb⟩ := same pos lt hx hy
  rw [negative pos] at hb
  have hz := hb.unique ((Red.sum (Ico 1 ((-y).val+1))
    (g := fun k => (-(k:ZMod q))^(n-1)) fun k _ => (Red.natCast k).neg.pow _).neg)
  rw [←hz]
  exact ha

#print axioms step
#print axioms negative
#print axioms reduce

end
end Proofs.Beal.VariableOrbitBernoulliReduction
