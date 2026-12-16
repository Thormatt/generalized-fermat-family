module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-! # Long division of the fractions i/p in base q

The prefix is read from the high end. Its successive remainders are the
least representatives of the Frobenius orbit. Each step appends one digit.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussFractions
noncomputable section
set_option maxHeartbeats 650000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def initial (i : ZMod p) (q t : ℕ) := i.val*q^t/p
def remainder (i : ZMod p) (q t : ℕ) := (i*(q:ZMod p)^t).val
def digit (i : ZMod p) (q t : ℕ) := remainder i q t*q/p

theorem remainder_eq (i : ZMod p) (q t : ℕ) : remainder i q t = i.val*q^t%p := by
  rw [remainder,← Nat.cast_pow,ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]

theorem parts (i : ZMod p) (q t : ℕ) :
    remainder i q t + p*initial i q t=i.val*q^t := by
  rw [remainder_eq,initial,Nat.mod_add_div]

theorem bound (i : ZMod p) (t : ℕ) : digit i q t < q := by
  rw [digit,Nat.div_lt_iff_lt_mul hp.out.pos,mul_comm q p]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hq.out.pos

theorem step (i : ZMod p) (q t : ℕ) :
    initial i q (t+1)=digit i q t + q*initial i q t ∧
      remainder i q (t+1) + p*digit i q t=q*remainder i q t := by
  have e : i.val*q^(t+1)=remainder i q t*q+p*(q*initial i q t) := by
    rw [pow_succ,←mul_assoc,←parts]
    ring
  constructor
  · rw [initial,e,Nat.add_mul_div_left _ _ hp.out.pos,digit]
  · rw [remainder_eq,e,Nat.add_mul_mod_self_left,digit,Nat.mod_add_div,mul_comm]

theorem append {x : ℕ} (y : ℕ) (hx : x<q) :
    (Nat.digits q (x + q*y)).sum = x + (Nat.digits q y).sum := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  · rw [Nat.digits_add q hq.out.one_lt _ _ hx h,List.sum_cons]
  push Not at h
  simp [h]

theorem next (i : ZMod p) (t : ℕ) :
    (Nat.digits q (initial i q (t+1))).sum =
      digit i q t + (Nat.digits q (initial i q t)).sum := by
  rw [(step i q t).1,append _ (bound i _)]

#print axioms step
#print axioms next
end
end Proofs.Beal.VariableOrbitGaussFractions
