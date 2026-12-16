module

public import Proofs.Beal.VariableOrbitPairBands
public import Proofs.Beal.VariableOrbitNearRoot
import Mathlib.Tactic

/-! # Absorbing the dyadic and harmonic costs into an arbitrarily small power -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairCost
noncomputable section

open Finset Filter
open VariableOrbitBridgeGram (cost)
open VariableOrbitBridgeVariance (V)
open VariableOrbitNearRoot (u large scale)
set_option maxHeartbeats 1400000

theorem budget (K : ℕ) {X v : ℕ} (xp : 0<X) (vp : 0<v)
    (high : X ≤ v^(2*K)) (big : 2*K*(34+32*K) ≤ v) :
    ((2*K*v:ℕ):ℝ) * cost X (X^2+1) ≤ (X:ℝ)^2 * (v:ℝ)^3 := by
  have vx : (1:ℝ) ≤ v := by exact_mod_cast vp
  have xx : (1:ℝ) ≤ X := by exact_mod_cast xp
  have hi := Real.log_le_log (by positivity : (0:ℝ)<X)
    (show (X:ℝ) ≤ (v:ℝ)^(2*K) by exact_mod_cast high)
  rw [Real.log_pow] at hi
  push_cast at hi
  have l : Real.log (4*(X:ℝ)^2) ≤ 3+4*(K:ℝ)*v := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left
      (show Real.log v ≤ v by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<v)])
      (by positivity : 0 ≤ 2*(K:ℝ))
    linarith only [hi,h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have c : cost X (X^2+1) ≤ (X:ℝ)^2*((34+32*(K:ℝ))*v) := by
    unfold cost VariableOrbitBridgeSpacing.height
    push_cast
    rw [show (2*(X:ℝ))^2 = 4*(X:ℝ)^2 by ring]
    have e : 10+8*Real.log (4*(X:ℝ)^2) ≤ (34+32*(K:ℝ))*v := by linarith
    linarith only [one_le_pow₀ xx (n:=2),mul_le_mul_of_nonneg_left e (sq_nonneg (X:ℝ))]
  refine (mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ (2*K*v:ℕ))).trans ?_
  push_cast
  have b : 2*(K:ℝ)*(34+32*(K:ℝ)) ≤ v := by exact_mod_cast big
  calc
    _ = (X:ℝ)^2 * (v:ℝ)^2 * (2*K*(34+32*(K:ℝ))) := by ring
    _ ≤ (X:ℝ)^2 * (v:ℝ)^2 * v := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- A smaller auxiliary root absorbs both logarithmic factors. -/
theorem sharp (K : ℕ) (kp : 0<K) :
    ∀ᶠ X : ℕ in atTop, ∀ (P R : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p≤X) →
      R ⊆ Finset.range (X^2+1) →
      ∑ p ∈ P, V R p ≤ (R.card:ℝ)*(X:ℝ)^2*(u K X:ℝ) := by
  let L := 3*K
  have lp : 0<L := by unfold L; positivity
  filter_upwards [scale L lp,(large L lp).eventually (eventually_gt_atTop 0),
    (large L lp).eventually (eventually_ge_atTop (2*L*(34+32*L))),eventually_gt_atTop 0]
    with X sc vp big xp P R pr sub
  let v := u L X
  have cover : X ≤ 2^(2*L*v) := calc
    _ ≤ v^(2*L) := sc.2
    _ ≤ (2^v)^(2*L) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := by rw [←pow_mul,mul_comm v]
  have uv : v^3 ≤ u K X := by
    have valid : (v^3)^K ≤ X := by rw [←pow_mul]; exact sc.1
    exact Nat.le_findGreatest (P:=fun i => i^K ≤ X)
      ((Nat.le_self_pow kp.ne' _).trans valid) valid
  refine (VariableOrbitPairBands.bound xp P R (2*L*v) pr
    (fun _ mem => (pr _ mem).2.trans cover) sub).trans ?_
  rw [mul_comm _ (R.card:ℝ),mul_assoc (R.card:ℝ),mul_assoc (R.card:ℝ)]
  have endcap : (v:ℝ)^3 ≤ (u K X:ℝ) := by exact_mod_cast uv
  exact mul_le_mul_of_nonneg_left ((budget L xp vp sc.2 big).trans
    (mul_le_mul_of_nonneg_left endcap (sq_nonneg (X:ℝ)))) (Nat.cast_nonneg R.card)

theorem bound (K : ℕ) (kp : 32≤K) :
    ∀ᶠ X : ℕ in atTop, ∀ (P R : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p≤X) →
      R ⊆ Finset.range (X^2+1) →
      ∑ p ∈ P, V R p ≤ (R.card:ℝ)*(X:ℝ)^2*(u K X:ℝ)^5 := by
  filter_upwards [sharp K (by omega)] with X h P R pr sub
  refine (h P R pr sub).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact_mod_cast Nat.le_self_pow (by decide : 5≠0) (u K X)

#print axioms budget
#print axioms sharp
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairCost
