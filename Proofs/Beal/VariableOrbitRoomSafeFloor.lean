module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! # Short blocks of consecutive power sums at floor samples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSafeFloor
open Finset
set_option maxHeartbeats 1400000

variable {p q j k l : ℕ}

def mark (p q k : ℕ) := k*q/p

def sample (p q j k : ℕ) [Fact q.Prime] : ZMod q :=
  ∑ i ∈ Icc 1 (k*q/p), (i:ZMod q)^j

theorem below (pos : 0<q) (hk : k<p) : mark p q k < q := by
  rw [mark,Nat.div_lt_iff_lt_mul (by omega),mul_comm q]
  exact Nat.mul_lt_mul_of_pos_right hk pos

theorem strict (pos : 0<p) (le : p≤q) (kl : k<l) :
    mark p q k < mark p q l := by
  rw [mark,mark,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le pos,add_mul,one_mul]
  exact le_trans (Nat.add_le_add (Nat.div_mul_le_self _ _) le)
    (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ kl)

theorem step (pos : 0<p) (le : p≤q) (lt : q<2*p) (k : ℕ) :
    mark p q (k+1) = mark p q k + 1 ∨ mark p q (k+1) = mark p q k + 2 := by
  have low := strict pos le (show k<k+1 by omega)
  have high : mark p q (k+1) < mark p q k + 3 := by
    rw [mark,mark,Nat.div_lt_iff_lt_mul pos,add_mul,one_mul,add_mul]
    have eq := Nat.mod_add_div (k*q) p
    rw [mul_comm p] at eq
    have r := Nat.mod_lt (k*q) pos
    omega
  omega

theorem first (pos : 0<p) (le : p≤q) (lt : q<2*p) : mark p q 1 = 1 := by
  have low := strict pos le (show 0<1 by decide)
  have high : mark p q 1 < 2 := by
    rwa [mark,Nat.div_lt_iff_lt_mul pos,one_mul]
  omega

theorem exists_single (big : 32<p) (le : p≤q) (short : q+2<2*p) :
    ∃ k, 1≤k ∧ k+1<p ∧ mark p q (k+1) = mark p q k + 1 := by
  by_contra! all
  have h (i : ℕ) (hi : 1 ≤ i) (ip : i<p) : 2*i=mark p q i+1 := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : i=0
      · rw [e,first (by omega) le (by omega)]
      have d := (step (by omega) le (by omega) i).resolve_left (all i (by omega) ip)
      rw [d]
      have := ih (by omega) (by omega)
      omega
  have := h (p-1) (by omega) (by omega)
  have := below (by omega : 0<q) (by omega : p-1<p)
  omega

variable [Fact q.Prime]

theorem one (j : ℕ) (e : mark p q k = 1) : sample p q j k = 1 := by
  unfold mark at e
  simp [sample,e]

theorem single (j : ℕ) (e : mark p q (k+1) = mark p q k + 1) :
    sample p q j (k+1) = sample p q j k + ((mark p q k+1:ℕ):ZMod q)^j := by
  unfold sample
  unfold mark at *
  rw [e,sum_Icc_succ_top (Nat.succ_pos _)]

theorem double (j : ℕ) (e : mark p q (k+1) = mark p q k + 2) :
    sample p q j (k+1) = sample p q j k + ((mark p q k+1:ℕ):ZMod q)^j +
      ((mark p q k+2:ℕ):ZMod q)^j := by
  unfold sample
  unfold mark at *
  rw [e,show k*q/p+2=k*q/p+1+1 by omega,sum_Icc_succ_top (Nat.succ_pos _),
    sum_Icc_succ_top (Nat.succ_pos _)]

theorem cast_mark [Fact p.Prime] (ne : p ≠ q) (a : (ZMod p)ˣ)
    (ha : (a:ZMod p) = (k:ZMod p)*q) :
    (mark p q k:ZMod q) = -((a:ZMod p).val:ZMod q)/p := by
  have np : (p:ZMod q) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    exact ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm
  have va : (a:ZMod p).val = k*q%p := by
    rw [ha,←Nat.cast_mul,ZMod.val_natCast]
  have e := Nat.mod_add_div (k*q) p
  rw [←va] at e
  have e' := congrArg (Nat.cast : ℕ → ZMod q) e
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero] at e'
  rw [eq_div_iff np,mark,mul_comm]
  exact eq_neg_of_add_eq_zero_right e'

theorem mark_eq [Fact p.Prime] (ne : p ≠ q) (a : (ZMod p)ˣ)
    (ha : (a:ZMod p) = (k:ZMod p)*q) (hk : k<p) :
    mark p q k = (-((a:ZMod p).val:ZMod q)/p).val := by
  rw [←cast_mark ne a ha,ZMod.val_natCast,Nat.mod_eq_of_lt
    (below (Fact.out : q.Prime).pos hk)]

#print axioms cast_mark
#print axioms exists_single
#print axioms single
#print axioms double

end Proofs.Beal.VariableOrbitRoomSafeFloor
