module

public import Proofs.Beal.VariableOrbitRoomCubicOrient
import Mathlib.Tactic

/-! # The two cyclotomic quotients for the cubic orientation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicComplement
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400

open VariableOrbitRoomCubicOrient (C)

variable {K : Type*} [Field K] {w z : K}

theorem formulas (hz : w^2=z) (a : z≠0) (b : 1-z^1≠0)
    (c : 1-z^2≠0) (d : 1-z^3≠0) (e : 1-z^8≠0) :
    C w = ((1-z^7)*(1-z^4))/(z*((1-z^1)*(1-z^8))) ∧
    1-C w = -(((1-z^5)*(1-z^6))*(1-z^4))/(z*(((1-z^2)*(1-z^3))*(1-z^8))) := by
  have pos : 1+z^4≠0 := by
    intro bad
    apply e
    linear_combination (1-z^4)*bad
  have eq : C w * (z*(1+z^4)) = 1+z+z^2+z^3+z^4+z^5+z^6 := by
    unfold C
    dsimp only
    rw [hz,div_mul_cancel₀ _ (mul_ne_zero a pos)]
  constructor
  · apply (eq_div_iff (mul_ne_zero a (mul_ne_zero b e))).mpr
    linear_combination (1-z^1)*(1-z^4)*eq
  · apply (eq_div_iff (mul_ne_zero a (mul_ne_zero (mul_ne_zero c d) e))).mpr
    linear_combination -((1-z^2)*(1-z^3)*(1-z^4))*eq

#print axioms formulas

end
end Proofs.Beal.VariableOrbitRoomCubicComplement
