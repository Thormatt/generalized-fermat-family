module

public import Proofs.Beal.VariableOrbitRayAuxThird
import Mathlib.Tactic

/-! # Reflect the small odd defect from the minus projection to the plus projection -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddSixth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {h : ℕ} {f : (ZMod 7)[X]}

theorem twist (odd : Odd h) :
    ((X:(ZMod 7)[X])^h - 1).comp (-X) = -(X^h+1) := by
  rw [sub_comp,pow_comp,X_comp,one_comp,odd.neg_pow]
  ring

theorem cubic (odd : Odd h) (cop : ¬7 ∣ h)
    (dv : f ∣ X^h+1) (small : f.natDegree ≤ 2) : f ∣ X^3+1 := by
  have t : f.comp (-X) ∣ X^h-1 := by
    rw [←dvd_comp_neg_X_iff,twist odd,dvd_neg]
    exact dv
  have low : (f.comp (-X)).natDegree ≤ 2 := by
    rwa [natDegree_comp,natDegree_neg,natDegree_X,mul_one]
  have m := VariableOrbitRayAuxThird.low odd cop t low
  rw [←dvd_comp_neg_X_iff,twist (by decide : Odd 3),dvd_neg] at m
  exact m

theorem sixth (dv : f ∣ X^3+1) : f ∣ X^6-1 := by
  exact dv.trans ⟨X^3-1,by ring⟩

#print axioms cubic
#print axioms sixth

end
end Proofs.Beal.VariableOrbitOddSixth
