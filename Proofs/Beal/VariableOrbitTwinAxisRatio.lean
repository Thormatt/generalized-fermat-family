module

public import Proofs.Beal.VariableOrbitRankAxis
import Mathlib.Tactic

/-! # An incompatible pair of shifted axis profiles -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinAxisRatio
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRankAxis (value)
open VariableOrbitRayOrbitSum (phase)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

/-- The same two labels must escape every proportionality in either direction.
The place witnessing failure may depend on both the scalar and the direction. -/
def Test (w : ZMod q) : Prop :=
  ∃ j k : ZMod p, (j≠0 ∧ j≠1 ∧ j≠ -1) ∧ (k≠0 ∧ k≠1 ∧ k≠ -1) ∧
    (∀ n : ℕ, ∃ u : U, value (phase w (u:ZMod p)) k ≠ (n:ZMod q) * value (phase w (u:ZMod p)) j) ∧
    (∀ n : ℕ, ∃ u : U, value (phase w (u:ZMod p)) j ≠ (n:ZMod q) * value (phase w (u:ZMod p)) k)

variable {w : ZMod q}

theorem order (hw : IsPrimitiveRoot w p) :
    orderOf (q:ZMod p) = Module.finrank (ZMod q) (ZMod q) := by
  have div : p ∣ q-1 := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one
    (hw.ne_zero hp.out.ne_zero))
  rw [Module.finrank_self,orderOf_eq_one_iff,← Nat.cast_one (R:=ZMod p),
    ZMod.natCast_eq_natCast_iff]
  exact (Nat.modEq_iff_dvd' hq.out.one_le).mpr div |>.symm

theorem conflict {j k : ZMod p} {c : ZMod q} (nc : c≠0)
    (apart : ∀ n : ℕ, ∃ u : U,
      value (phase w (u:ZMod p)) k ≠ (n:ZMod q) * value (phase w (u:ZMod p)) j)
    (n : ℕ) (eq : ∀ u : U, c * value (phase w (u:ZMod p)) k =
      (n:ZMod q) * (c * value (phase w (u:ZMod p)) j)) : False := by
  obtain ⟨u,ne⟩ := apart n
  exact ne (mul_left_cancel₀ nc ((eq u).trans (mul_left_comm _ _ _)))

#print axioms order
#print axioms conflict

end
end Proofs.Beal.VariableOrbitTwinAxisRatio
