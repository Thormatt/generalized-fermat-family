module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! # Two small positive multipliers meeting the same Frobenius orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelCollision
noncomputable section

variable {p q v : ℕ} [hp : Fact p.Prime]

theorem collision (small : v+1 < p) (wide : p ≤ v * orderOf (q:ZMod p)) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ b≤v+1 ∧
      ∃ i j : ℕ, (a:ZMod p)*(q:ZMod p)^i = (b:ZMod p)*(q:ZMod p)^j := by
  let d := orderOf (q:ZMod p)
  let f : Fin (v+1) × Fin d → ZMod p := fun x =>
    ((x.1.val+1:ℕ):ZMod p) * (q:ZMod p)^x.2.val
  have pos : 0<d := Nat.pos_of_mul_pos_left (hp.out.pos.trans_le wide)
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.succ_mul]
    exact lt_of_le_of_lt wide (Nat.lt_add_of_pos_right pos))
  have diff : x.1.val ≠ y.1.val := by
    intro h
    have nz : ((y.1.val+1:ℕ):ZMod p) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    unfold f at eq
    rw [h] at eq
    have e := mul_left_cancel₀ nz eq
    exact ne (Prod.ext (Fin.ext h)
      (Fin.ext (pow_injOn_Iio_orderOf x.2.isLt y.2.isLt e)))
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ⟨x.1.val+1,y.1.val+1,by omega,by omega,by omega,x.2.val,y.2.val,eq⟩
  · exact ⟨y.1.val+1,x.1.val+1,by omega,by omega,by omega,y.2.val,x.2.val,eq.symm⟩

#print axioms collision

end
end Proofs.Beal.VariableOrbitCancelCollision
