module

public import Proofs.Beal.VariableOrbitRoomSafeOrder
public import Proofs.Beal.VariableOrbitRoomSafeUnit
import Mathlib.Tactic

/-! # The single-step and two-step constraints are incompatible -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeMiddle
open VariableOrbitRoomSafeFloor

variable {p q j : ℕ} [Fact q.Prime]

theorem constant (big : 32<p) (le : p≤q) (short : q+2<2*p) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = c := by
  intro eq
  obtain ⟨k,lo,hi,x,nx,hx⟩ := VariableOrbitRoomSafeUnit.change big le short j
  rw [eq _ (by omega) hi,eq _ lo (by omega)] at hx
  exact pow_ne_zero j nx (add_left_cancel (hx.symm.trans (add_zero c).symm))

theorem mixed [Fact p.Prime] (big : 32<p) (le : p≤q) (short : q+2<2*p)
    (jp : 0<j) (c : ZMod q) :
    ¬ ∀ k : ℕ, 1≤k → k<p → sample p q j k = (legendreSym p (k:ℤ):ZMod q)*c := by
  intro eq
  obtain ⟨x,nx,bad⟩ := VariableOrbitRoomSafeUnit.witness big le short c eq
  exact bad (VariableOrbitRoomSafeOrder.fourth big le (by omega) jp c eq x nx)

#print axioms constant
#print axioms mixed

end Proofs.Beal.VariableOrbitRoomSafeMiddle
