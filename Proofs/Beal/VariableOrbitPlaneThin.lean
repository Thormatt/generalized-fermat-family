module

public import Proofs.Beal.VariableOrbitPlaneUnit
import Mathlib.Tactic

/-! # Almost every pair avoids the two small strips, the diagonal and residue one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneThin
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower)
open VariableOrbitPlaneBox (space primes mem)

private theorem size {X v n : ℕ} (pos : 0<v) (lo : v^4 ≤ X) (hi : X ≤ v*n) :
    v*(X.sqrt+1) ≤ 2*n := by
  have root : v^2 ≤ X.sqrt := Nat.le_sqrt'.mpr (by rw [←pow_mul]; exact lo)
  have full : 1 ≤ X.sqrt := (show 1 ≤ v^2 by exact Nat.pow_pos pos).trans root
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    v*(v*(X.sqrt+1)) = v^2*(X.sqrt+1) := by ring
    _ ≤ X.sqrt * (2*X.sqrt) := Nat.mul_le_mul root (by omega)
    _ = 2*X.sqrt^2 := by ring
    _ ≤ 2*(v*n) := Nat.mul_le_mul_left _ ((Nat.sqrt_le' X).trans hi)
    _ = v*(2*n) := by ring

theorem rate {X v : ℕ} {P Q : Finset ℕ} (pos : 0<v) (lo : v^4 ≤ X)
    (left : ∀ p ∈ P, p≤X) (right : ∀ q ∈ Q, q≤X)
    (lp : X ≤ v*P.card) (lq : X ≤ v*Q.card) :
    (#{x ∈ P ×ˢ Q | ¬ Clean x.1 x.2}:ℝ)/(P ×ˢ Q).card ≤ 32/(v:ℝ) := by
  have xp : 0<X := (Nat.pow_pos pos).trans_le lo
  have pp := Nat.pos_of_mul_pos_left (xp.trans_le lp)
  have qp := Nat.pos_of_mul_pos_left (xp.trans_le lq)
  rw [card_product,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast calc
    _ ≤ 8*(X.sqrt+1)*(P.card+Q.card)*v :=
      Nat.mul_le_mul_right v (VariableOrbitPlaneUnit.count left right)
    _ = 8*((v*(X.sqrt+1))*P.card+(v*(X.sqrt+1))*Q.card) := by ring
    _ ≤ 8*((2*Q.card)*P.card+(2*P.card)*Q.card) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ (size pos lo lq))
        (Nat.mul_le_mul_right _ (size pos lo lp)))
    _ = 32*(P.card*Q.card) := by ring

theorem bound {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | ¬ Clean x.1 x.2}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  have upper : Tendsto (fun X => 32/(u 4 X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large 4 (by decide)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => div_nonneg (by positivity) (by positivity)) ?_
  filter_upwards [VariableOrbitPlaneBox.all 4 (by decide) left,
    VariableOrbitPlaneBox.all 4 (by decide) right,
    (large 4 (by decide)).eventually (eventually_gt_atTop 0)] with X lp lq pos
  exact rate pos (lower 4 (by decide) X)
    (fun _ h => (mem.mp h).2.1) (fun _ h => (mem.mp h).2.1) lp lq

#print axioms rate
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneThin
