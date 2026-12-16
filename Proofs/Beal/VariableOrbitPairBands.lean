module

public import Proofs.Beal.VariableOrbitBridgeTotal
import Mathlib.Tactic

/-! # Dyadic summation of additive residue variances -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairBands
noncomputable section

open Finset
open VariableOrbitBridgeFrequencies (Band)
open VariableOrbitBridgeGram (cost)
open VariableOrbitBridgeSpacing (height)
open VariableOrbitBridgeVariance (V)
set_option maxHeartbeats 1300000

private theorem log_nonneg {X : ℕ} (pos : 0<X) : 0 ≤ Real.log (height X) := by
  have hp : 0 < height X := by unfold height; positivity
  exact Real.log_nonneg (by exact_mod_cast hp)

theorem mono {Y X : ℕ} (pos : 0<Y) (le : Y≤X) (N : ℕ) :
    cost Y N ≤ cost X N := by
  have h : (height Y:ℝ) ≤ height X :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 2)
  have hp : 0 < height Y := by unfold height; positivity
  have log := Real.log_le_log (by positivity) h
  have lg := log_nonneg pos
  unfold cost
  exact add_le_add_right (mul_le_mul h (by linarith) (by positivity) (by positivity)) _

/-- The cut at X is independent of the enclosing power of two. -/
theorem bound {X N : ℕ} (pos : 0<X) (P R : Finset ℕ) (j : ℕ)
    (pr : ∀ p ∈ P, p.Prime ∧ p≤X) (hi : ∀ p ∈ P, p≤2^j) (sub : R ⊆ range N) :
    ∑ p ∈ P, V R p ≤ (j:ℝ)*R.card*cost X N := by
  induction j generalizing P with
  | zero =>
    have empty : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p mem =>
      (pr p mem).1.one_lt.not_ge (by simpa using hi p mem)
    simp [empty]
  | succ j ih =>
    let A := {p ∈ P | p≤2^j}
    let B := {p ∈ P | ¬p≤2^j}
    have prev := ih A (fun _ h => pr _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
    have band : Band (2^j) B := by
      refine ⟨fun _ h => (pr _ (mem_filter.mp h).1).1,
        fun _ h => lt_of_not_ge (mem_filter.mp h).2,fun p h => ?_⟩
      rw [←pow_succ']
      exact hi p (mem_filter.mp h).1
    have block : ∑ p ∈ B, V R p ≤ R.card * cost X N := by
      rcases eq_empty_or_nonempty B with e|⟨p,hp⟩
      · rw [e,sum_empty]
        have lg := log_nonneg pos
        unfold cost
        positivity
      have le := (band.low p hp).le.trans (pr p (mem_filter.mp hp).1).2
      rw [VariableOrbitBridgeTotal.expand]
      exact (VariableOrbitBridgeSieve.bound band sub).trans
        (mul_le_mul_of_nonneg_left (mono (by positivity) le _) (by positivity))
    rw [←sum_filter_add_sum_filter_not P (fun p => p≤2^j)]
    exact (add_le_add prev block).trans_eq (by push_cast;ring)

#print axioms mono
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairBands
