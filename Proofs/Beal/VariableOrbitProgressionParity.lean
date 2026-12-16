module

public import Proofs.Beal.VariableOrbitProgressionRows
import Mathlib.Tactic

/-! # Oddness of each mixed row by reflection of the two intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionParity
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MonoidAlgebra VariableOrbitProgressionConvolution
open VariableOrbitProgressionSum (opposite constant)
variable {q t : ℕ} [hq : Fact q.Prime] (p : ℕ) [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "F" => ZMod q

theorem complement (cls : (p:F)= -1) (i : U) :
    ((-i:U):ZMod p).val%q+(i:ZMod p).val%q=q-1 := by
  let _ : NeZero (i:ZMod p) := ⟨i.ne_zero⟩
  have lo := Nat.mod_lt (i:ZMod p).val hq.out.pos
  have neg : (-1:F).val = q-1 := by rw [ZMod.val_neg_of_ne_zero _,ZMod.val_one]
  have h : ((i:ZMod p).val:F).val ≤ (-1:F).val := by
    rw [ZMod.val_natCast,neg]
    omega
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero _,←ZMod.val_natCast,
    Nat.cast_sub (i:ZMod p).val_lt.le,cls,ZMod.val_sub h,neg,ZMod.val_natCast]
  omega

theorem z_B (cls : (p:F)= -1) (odd : Odd q)
    (lo : 1<t) (hi : t<q-1) (ev : Even t) : z p q*B p q t= -B p q t := by
  let e := q-1-t
  have pos : 0 < e := by unfold e;omega
  have lt : e < q-1 := by unfold e;omega
  have even : Even e := by
    obtain ⟨k,hk⟩ := odd
    obtain ⟨u,hu⟩ := ev
    exact ⟨k-u,by unfold e;omega⟩
  apply MonoidAlgebra.ext
  ext i
  rw [z,coeff_single_mul_apply,inv_neg,inv_one,neg_one_mul,B,coeff_neg,
    Finsupp.neg_apply,coeff_pack,coeff_pack,one_mul,eq_neg_iff_add_eq_zero,←mul_add,
    ←opposite (Nat.mod_lt _ hq.out.pos) even,
    ←VariableOrbitProgressionSum.one (Nat.mod_lt _ hq.out.pos) e,←sum_add_distrib]
  suffices k : ∀ b : V,
      (if ((-b:V):F).val ≤ ((-i:U):ZMod p).val%q then (b:F)^e else 0) +
      (if (b:F).val ≤ (i:ZMod p).val%q then (b:F)^e else 0) = (b:F)^e by
    rw [sum_congr rfl (fun b _ => k b),FiniteField.sum_pow_units,ZMod.card,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt pos lt),mul_zero]
  intro b
  let _ : NeZero (b:F) := ⟨b.ne_zero⟩
  have c := complement p cls i
  have y := (b:F).val_lt
  rw [Units.val_neg,ZMod.val_neg_of_ne_zero _]
  split_ifs <;> first | omega | simp

#print axioms complement
#print axioms z_B

end
end Proofs.Beal.VariableOrbitProgressionParity
