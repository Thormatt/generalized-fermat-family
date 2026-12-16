module

public import Proofs.Beal.VariableOrbitBridgeDegree
import Mathlib.Tactic

/-! # A large Frobenius order at p minus one controls every character order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassIndex
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {m d q B : ℕ}

theorem index (pos : 0 < m) (dv : d ∣ m)
    (big : m ≤ B * orderOf (q:ZMod m)) : d ≤ B * orderOf (q:ZMod d) := by
  have dp := Nat.pos_of_dvd_of_pos dv pos
  let _ : NeZero m := ⟨pos.ne'⟩
  let _ : NeZero d := ⟨dp.ne'⟩
  let e := orderOf (q:ZMod d)
  have op : 0 < orderOf (q:ZMod m) := Nat.pos_of_mul_pos_left (pos.trans_le big)
  let f : ZMod m →+* ZMod d := ZMod.castHom dv (ZMod d)
  have red : f (q:ZMod m) ^ e=1 := by rw [map_natCast]; exact pow_orderOf_eq_one _
  have ep : 0 < e := by
    have eq := congrArg f (pow_orderOf_eq_one (q:ZMod m))
    rw [map_pow,map_natCast,map_one] at eq
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one eq) op
  let y := (q:ZMod m)^e
  have yp : 0 < orderOf y := Nat.pos_of_dvd_of_pos (orderOf_pow_dvd e) op
  let u (i : ℕ) := (y^i).val
  have eq (i : ℕ) : u i % d = (1:ZMod d).val := by
    have h := congrArg f (ZMod.natCast_zmod_val (y^i))
    rw [map_natCast,show f (y^i)=1 by rw [map_pow,show f y=1 by rw [show y=(q:ZMod m)^e from rfl,map_pow,red],one_pow]] at h
    exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val h)
  have bound : orderOf y ≤ m/d := by
    let a (i : ℕ) := u i / d
    have inj : Set.InjOn a ↑(range (orderOf y)) := by
      intro i hi j hj h
      apply pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj)
      apply ZMod.val_injective m
      change u i / d = u j / d at h
      have eij := (eq i).trans (eq j).symm
      change u i=u j
      exact (Nat.mod_add_div (u i) d).symm.trans (by rw [h,eij,Nat.mod_add_div])
    have sub : (range (orderOf y)).image a ⊆ range (m/d) := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr
        (by rw [Nat.div_mul_cancel dv];exact ZMod.val_lt _))
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  have le : orderOf (q:ZMod m) ≤ e*(m/d) := by
    apply le_trans _ (Nat.mul_le_mul_left e bound)
    exact orderOf_le_of_pow_eq_one (Nat.mul_pos ep yp)
      (by rw [pow_mul];exact pow_orderOf_eq_one y)
  apply le_of_mul_le_mul_right _ (show 0 < m/d from yp.trans_le bound)
  rw [Nat.mul_div_cancel' dv,mul_assoc]
  exact big.trans (Nat.mul_le_mul_left B le)

#print axioms index

end
end Proofs.Beal.VariableOrbitMassIndex
