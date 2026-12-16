module

public import Proofs.Beal.VariableOrbitOddMomentGrid
import Mathlib.Tactic

/-! # Group a row into its consecutive rational intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentRange
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid
variable {q H h b m : ℕ} {R : Type*} [AddCommMonoid R]

theorem ceil_le (hq : 0<q) : edge q H h ≤ b ↔ h*H ≤ q*b := by
  unfold edge
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,mul_comm b q]
  omega

theorem mono (hq : 0<q) (H h : ℕ) : edge q H h ≤ edge q H (h+1) :=
  (ceil_le hq).mpr ((Nat.mul_le_mul_right H (Nat.le_succ h)).trans
    ((ceil_le hq).mp le_rfl))

theorem member (hq : 0<q)
    (hb : b ∈ Ico (edge q H h) (edge q H (h+1))) : q*b/H=h := by
  apply Nat.div_eq_of_lt_le
  · exact (ceil_le hq).mp (mem_Ico.mp hb).1
  exact lt_of_not_ge fun e => (mem_Ico.mp hb).2.not_ge ((ceil_le hq).mpr e)

theorem end_eq (hq : 0<q) (H m : ℕ) : edge q H (q*m)=m*H := by
  apply le_antisymm
  · exact (ceil_le hq).mpr (by rw [mul_assoc])
  apply le_of_mul_le_mul_left _ hq
  rw [←mul_assoc]
  exact (ceil_le hq).mp le_rfl

theorem split (hq : 0<q) (f : ℕ → ℕ → R) (n : ℕ) :
    ∑ h ∈ range n, ∑ b ∈ Ico (edge q H h) (edge q H (h+1)), f h b =
     ∑ b ∈ range (edge q H n), f (q*b/H) b := by
  induction n with
  | zero =>
    have e : edge q H 0 = 0 := Nat.eq_zero_of_le_zero ((ceil_le hq).mpr (by simp))
    simp [e]
  | succ n ih =>
    rw [sum_range_succ,ih,←sum_range_add_sum_Ico _ (mono hq H n)]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [member hq hb]

theorem tower_sum (hq : 0<q) (P : ℕ → ZMod q) (s e : Bool)
    (A a m : ℕ) :
    tower q P s e A H a m = ∑ b ∈ range (m*H),
      term q P s A (q*b/(m*H)) (offset q e a m (b/H) b) := by
  unfold tower
  rw [split hq,end_eq hq]
  apply sum_congr rfl
  intro b _
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm H q,
    Nat.mul_div_mul_left _ _ hq,mul_comm H m]

#print axioms split
#print axioms tower_sum

end
end Proofs.Beal.VariableOrbitOddMomentRange
