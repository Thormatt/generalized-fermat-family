module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Binomial moments on the multiplicative residue group

The falling factorial recurrence shifts the character exponent by one.
It gives the entire triangular range of zero moments and the exact diagonal.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussMoment
open Finset
noncomputable section
set_option maxHeartbeats 600000

variable {q k j : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

def moment (q : ℕ) [Fact q.Prime] (k j : ℕ) : ZMod q :=
  ∑ x : (ZMod q)ˣ, ((x:ZMod q)^k)⁻¹ * ((x:ZMod q).val.choose j : ZMod q)

theorem start (k : ℕ) : moment q k 0 = if q-1 ∣ k then -1 else 0 := by
  rw [moment,← Equiv.sum_comp (Equiv.inv Fˣ)]
  simpa only [Equiv.inv_apply,Units.val_inv_eq_inv_val,inv_pow,inv_inv,
    Nat.choose_zero_right,Nat.cast_one,mul_one,ZMod.card] using FiniteField.sum_pow_units F k

theorem choose (x : F) (j : ℕ) :
    (x.val.choose (j+1):F) * (j+1:F) = (x.val.choose j:F)*(x-j) := by
  have e := congrArg (Nat.cast (R:=F)) (Nat.add_one_mul_choose_eq x.val j)
  rw [Nat.choose_succ_succ] at e
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  linear_combination -e

theorem step (k j : ℕ) :
    moment q (k+1) (j+1) * (j+1:F) =
      moment q k j - moment q (k+1) j * (j:F) := by
  rw [moment,moment,moment,sum_mul,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc,choose,pow_succ]
  have nx := x.ne_zero
  field_simp

theorem below (hj : j<k) (hk : k<q-1) : moment q k j = 0 := by
  induction j generalizing k with
  | zero => exact (start k).trans (ite_eq_right (Nat.not_dvd_of_pos_of_lt hj hk))
  | succ j ih =>
    obtain _|k := k
    · omega
    have n : (j+1:F) ≠ 0 := by
      rw [←Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega)
    apply mul_right_cancel₀ n
    rw [step,ih (by omega : j<k) (by omega),ih (by omega : j<k+1) hk,zero_mul,zero_mul,
      sub_zero]

theorem diagonal (hk : k<q-1) : moment q k k * (k.factorial:F) = -1 := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,←mul_assoc,step,
      below (by omega : k<k+1) hk,zero_mul,sub_zero,ih (by omega)]

theorem leading (hk : k<q-1) : moment q k k ≠ 0 :=
  left_ne_zero_of_mul ((diagonal hk).symm ▸ neg_ne_zero.mpr one_ne_zero)

#print axioms start
#print axioms below
#print axioms diagonal
#print axioms leading
end
end Proofs.Beal.VariableOrbitGaussMoment
