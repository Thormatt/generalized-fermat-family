module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # A linear pass through all partial power sums

The low digit is the last sum, so appending a digit uses just the
previous accumulator and one new power.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepPrefix
open Finset
set_option maxHeartbeats 1100000

def word (q e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := word q e n
    (a % q + (n+1)^e) % q + q*a

def read (q e i : ℕ) := (word q e (q-1) / q^(q-1-i)) % q

variable {q n i : ℕ} [hq : Fact q.Prime]

theorem step (e n : ℕ) : word q e (n+1) / q = word q e n := by
  rw [word,Nat.add_mul_div_left _ _ hq.out.pos,Nat.div_eq_of_lt (Nat.mod_lt _ hq.out.pos),
    zero_add]

theorem initial (e : ℕ) (hi : i≤n) : word q e n / q^(n-i) = word q e i := by
  induction n with
  | zero => rw [show i=0 by omega,Nat.sub_self,pow_zero,Nat.div_one]
  | succ n ih =>
    obtain h|rfl := hi.lt_or_eq
    · rw [show n+1-i=n-i+1 by omega,pow_succ',←Nat.div_div_eq_div_mul,step,ih (by omega)]
    rw [Nat.sub_self,pow_zero,Nat.div_one]

theorem cast_word (e n : ℕ) :
    (word q e n : ZMod q) = ∑ k ∈ Ico 1 (n+1), (k:ZMod q)^e := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
      ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_mod,ih,Nat.cast_pow,sum_Ico_succ_top (by omega : 1≤n+1)]

theorem cast (e : ℕ) (hi : i<q) :
    (read q e i : ZMod q) = ∑ k ∈ Ico 1 (i+1), (k:ZMod q)^e := by
  rw [read,initial e (show i≤q-1 by omega),ZMod.natCast_mod,cast_word]

#print axioms initial
#print axioms cast
end Proofs.Beal.VariableOrbitSweepPrefix
