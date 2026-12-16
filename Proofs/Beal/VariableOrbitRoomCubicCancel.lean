module

public import Proofs.Beal.VariableOrbitRoomCubicTangent
public import Proofs.Beal.VariableOrbitRoomCubicCross
import Mathlib.Tactic

/-! # The linear cancellation and surviving cubic at infinity -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicCancel
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicOrient (V partner sign)
open VariableOrbitRoomCubicLabels (L row cubic)
open VariableOrbitRoomCubicTangent (formula)

variable {F : Type*} [Field F] {w : F}

private theorem four {F : Type*} [Field F] (two : (2:F) ≠ 0) : (4:F) ≠ 0 := by
  rw [show (4:F)=2^2 by ring]
  exact pow_ne_zero _ two

private theorem values (nw : w ≠ 0) (two : (2:F) ≠ 0) (i : Fin 8) :
    V i 0 w = (L (w^2) (row i).1 + L (w^2) (row i).2.1) / 4 ∧
    V i 1 w = (L (w^2) (row i).1 - L (w^2) (row i).2.1) / 4 ∧
    V i 2 w = (L (w^2) (row i).1 + L (w^2) (row i).2.2) / 4 ∧
    V i 3 w = (L (w^2) (row i).1 - L (w^2) (row i).2.2) / 4 := by
  simp only [eq_div_iff (four two),mul_comm _ (4:F),formula nw]
  norm_num [partner,sign,sub_eq_add_neg]

theorem linear (nw : w ≠ 0) (two : (2:F) ≠ 0) (i : Fin 8) :
    V i 0 w + V i 1 w - V i 2 w - V i 3 w = 0 := by
  obtain ⟨a,b,c,d⟩ := values nw two i
  rw [a,b,c,d]
  ring

theorem third (nw : w ≠ 0) (two : (2:F) ≠ 0) (i : Fin 8) :
    (V i 0 w)^3 + (V i 1 w)^3 - (V i 2 w)^3 - (V i 3 w)^3 =
      6/64 * cubic (L (w^2)) i := by
  obtain ⟨a,b,c,d⟩ := values nw two i
  rw [a,b,c,d,cubic,show (64:F)=4^3 by ring]
  simp only [div_pow]
  ring

#print axioms linear
#print axioms third

end
end Proofs.Beal.VariableOrbitRoomCubicCancel
