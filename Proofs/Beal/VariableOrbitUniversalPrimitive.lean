module

public import Proofs.Beal.VariableOrbitUniversalCut
public import Proofs.Beal.VariableOrbitProgressionHarmonic
import Mathlib.Tactic

/-! # A periodic integral primitive of the binomial increment -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalPrimitive
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitUniversalCut
open VariableOrbitProgressionHarmonic (tile harmonic last reduction)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q

def w (q k : ℕ) : ℤ := (-1:ℤ)^k * (q.choose k / q : ℕ)

def jump (p q : ℕ) [Fact q.Prime] (j : ℕ) : ℤ := w q (-(p:ZMod q)*j).val

def primitive (p q : ℕ) [Fact q.Prime] (x : ℕ) : ℤ :=
  ∑ j ∈ Ico 1 ((label p q x).val+1), jump p q j

theorem start : w q 0 = 0 := by
  simp [w,Nat.div_eq_of_lt hq.out.one_lt]

theorem scaled {k : ℕ} (lo : 0<k) (hi : k<q) :
    (q:ℤ)*w q k=(-1:ℤ)^k*q.choose k := by
  rw [w,mul_left_comm,←Nat.cast_mul,Nat.mul_div_cancel' (hq.out.dvd_choose_self lo.ne' hi)]

theorem mod_w {k : ℕ} (hi : k<q) : (w q k:Q) = -(k:Q)⁻¹ := by
  cases k with
  | zero => simp [start]
  | succ k =>
    have dif : tile q (k+1)=tile q k+w q (k+1) := by
      rw [tile,sum_Ico_succ_top (by omega : 1 ≤ k+1)]
      rfl
    have eq := reduction hi
    rw [dif,Int.cast_add,reduction (by omega),harmonic,harmonic,
      sum_Ico_succ_top (by omega : 1≤k+1)] at eq
    linear_combination eq

theorem mod_primitive (p x : ℕ) :
    (primitive p q x:Q)=(p:Q)⁻¹*harmonic q (label p q x).val := by
  rw [primitive,Int.cast_sum,harmonic,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [jump,mod_w (ZMod.val_lt _),ZMod.natCast_zmod_val,mul_inv,inv_neg,neg_mul,neg_neg]

theorem periodic (p x : ℕ) : primitive p q (x+q)=primitive p q x := by
  simp only [primitive,label,Nat.cast_add,ZMod.natCast_self,add_zero]

variable (h : p≠q) (odd : Odd q)
include h odd

theorem full : ∑ j ∈ Ico 1 q, jump p q j = 0 := by
  have perm : ∑ j ∈ range q, jump p q j = ∑ k ∈ range q, w q k := by
    apply sum_bij (fun (j : ℕ) _ => (-(p:Q)*j).val)
    · exact fun j _ => mem_range.mpr (ZMod.val_lt _)
    · intro i hi j hj eq
      have eq' := mul_left_cancel₀ (neg_ne_zero.mpr (prime_ne h)) (ZMod.val_injective q eq)
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
        using congrArg ZMod.val eq'
    · intro k hk
      refine ⟨(label p q k).val,mem_range.mpr (ZMod.val_lt _),?_⟩
      rw [ZMod.natCast_zmod_val,neg_mul,recover h,neg_neg,ZMod.val_natCast_of_lt (mem_range.mp hk)]
    · exact fun _ _ => rfl
  have sum := last odd
  rw [tile,Nat.sub_add_cancel hq.out.one_le,sum_Ico_eq_sub _ hq.out.one_le] at sum
  rw [sum_Ico_eq_sub _ hq.out.one_le,perm]
  change (∑ k ∈ range q, w q k)-(∑ k ∈ range 1, w q k)=0 at sum
  simpa only [sum_range_one,jump,Nat.cast_zero,mul_zero,ZMod.val_zero] using sum

theorem difference (x : ℕ) :
    primitive p q x-primitive p q (x+p)=w q (x%q) := by
  have shift : label p q (x+p)=label p q x-1 := by
    rw [label,label,Nat.cast_add,mul_add,neg_mul _ (p:Q),inv_mul_cancel₀ (prime_ne h),sub_eq_add_neg]
  have val : jump p q (label p q x).val=w q (x%q) := by
    rw [jump,ZMod.natCast_zmod_val,neg_mul,recover h,neg_neg,ZMod.val_natCast]
  rw [←val,primitive,primitive,shift]
  cases eq : (label p q x).val with
  | zero =>
    have z : label p q x = 0 := ZMod.val_injective q (eq.trans ZMod.val_zero.symm)
    rw [z,zero_sub,ZMod.val_neg_of_ne_zero,ZMod.val_one,Nat.sub_add_cancel hq.out.one_le,full h odd]
    simp [jump,start]
  | succ i =>
    have r : label p q x=(i:Q)+1 := by
      rw [←Nat.cast_one (R:=Q),←Nat.cast_add,←eq,ZMod.natCast_zmod_val]
    have d : (label p q x-1).val=i := by
      rw [r,add_sub_cancel_right,ZMod.val_natCast_of_lt (by have := (label p q x).val_lt;omega)]
    rw [d,sum_Ico_succ_top (by omega : 1 ≤ i+1),add_sub_cancel_left]

#print axioms difference
#print axioms mod_primitive

end
end Proofs.Beal.VariableOrbitUniversalPrimitive
