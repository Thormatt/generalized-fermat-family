module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A full-order count from powers of arbitrary finite samples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseMobius
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset ArithmeticFunction
variable {α : Type} {p : ℕ}
local notation "P" => ZMod p

def tally (S : Finset α) (f : α → P) (n : ℕ) : ℕ := #{i ∈ S | orderOf (f i)=n}
def roots (S : Finset α) (f : α → P) (n : ℕ) : ℕ := #{i ∈ S | f i^n=1}

theorem split (S : Finset α) (f : α → P) (n : ℕ) (pos : 0<n) :
    ∑ d ∈ n.divisors, tally S f d = roots S f n := by
  classical
  unfold tally roots
  refine (Finset.card_biUnion ?_).symm.trans ?_
  · simp +contextual [Set.PairwiseDisjoint, Set.Pairwise, disjoint_iff, Finset.ext_iff]
  congr 1
  ext i
  simp [pos.ne',orderOf_dvd_iff_pow_eq_one,and_comm]

theorem invert (S : Finset α) (f : α → P) {n : ℕ} (pos : 0<n) :
    (tally S f n:ℝ) = ∑ d ∈ n.divisors, (moebius d:ℝ)*(roots S f (n/d):ℝ) := by
  have h (m : ℕ) (hm : 0<m) :
      ∑ d ∈ m.divisors, (tally S f d:ℝ) = (roots S f m:ℝ) := by
    exact_mod_cast split S f m hm
  have r := (sum_eq_iff_sum_mul_moebius_eq
    (f:=fun d => (tally S f d:ℝ)) (g:=fun d => (roots S f d:ℝ))).mp h n pos
  rw [Nat.sum_divisorsAntidiagonal (fun u v => (moebius u:ℝ)*(roots S f v:ℝ))] at r
  exact r.symm

#print axioms split
#print axioms invert

end
end Proofs.Beal.VariableOrbitReverseMobius
