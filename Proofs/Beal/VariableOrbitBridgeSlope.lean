module

public import Proofs.Beal.VariableOrbitSlopeBound
import Mathlib.Tactic

/-! # The slope condition throughout the two growing intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeSlope

theorem slope (t p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (big : 8 ≤ t) (lo : t^64 < p) (hi : p ≤ 2*t^64)
    (gt : t^104 < q) (le : q ≤ 2*t^104) : p < q ∧ VariableAwaySlope.Sound p q := by
  have large : 2 < p := by have := Nat.le_self_pow (by decide : 64 ≠ 0) t; omega
  have ph : p ≤ t^104 := calc
    _ ≤ 2*t^64 := hi
    _ ≤ t^40*t^64 := Nat.mul_le_mul_right _
      ((by omega : 2 ≤ t).trans (Nat.le_self_pow (by decide) _))
    _ = t^104 := by rw [← pow_add]
  have lt := ph.trans_lt gt
  refine ⟨lt,VariableOrbitSlopeBound.quadratic lt.ne'
    (hp.out.odd_of_ne_two large.ne') (hq.out.odd_of_ne_two (large.trans lt).ne') ?_⟩
  have gain : 33 ≤ t^24 := calc
    _ ≤ 8^2 := by decide
    _ ≤ t^2 := Nat.pow_le_pow_left big _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    12*q + 9*p ≤ 33*t^104 := by omega
    _ ≤ t^24*t^104 := Nat.mul_le_mul_right _ gain
    _ = (t^64)^2 := by rw [←pow_add, ←pow_mul]
    _ ≤ p^2 := Nat.pow_le_pow_left lo.le _

#print axioms slope
end Proofs.Beal.VariableOrbitBridgeSlope
