module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! # The uniform degree cutoff on prime pairs with both coordinates at most X -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneCut
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {X v : ℕ}

def k (X v : ℕ) : ℕ := Nat.sqrt X / v^7

theorem lower (large : 2 ≤ v) (_le : v^32 ≤ X) : X ≤ (2 * (2*k X v+1)*v^7)^2 := by
  have h : 0<v^7 := by positivity
  have lt : Nat.sqrt X + 1 ≤ (k X v + 1) * v^7 := Nat.succ_le_of_lt
    ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _))
  exact (Nat.lt_succ_sqrt' X).le.trans
    (Nat.pow_le_pow_left (lt.trans (Nat.mul_le_mul_right _ (by omega))) _)

theorem margin (_large : 2 ≤ v) (le : v^32 ≤ X) : v^16 ≤ Nat.sqrt X := by
  rw [Nat.le_sqrt', ← pow_mul]
  exact le

theorem upper (large : 2 ≤ v) (le : v^32 ≤ X) : (k X v+1)*v^7 ≤ 2*Nat.sqrt X := by
  rw [add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _)
    ((Nat.pow_le_pow_right (by omega : 0<v) (by decide : 7≤16)).trans (margin large le))

theorem small (large : 2 ≤ v) (le : v^32 ≤ X) : 2*k X v+1 ≤ Nat.sqrt X := by
  have h : 4 ≤ v^7 := le_trans (by decide : 4 ≤ 2^7) (Nat.pow_le_pow_left large 7)
  have b := (Nat.mul_le_mul_left (k X v+1) h).trans (upper large le)
  omega

#print axioms lower
#print axioms upper
#print axioms small

end
end Proofs.Beal.VariableOrbitPlaneCut
