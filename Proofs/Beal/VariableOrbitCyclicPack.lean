module

public import Proofs.Beal.VariableOrbitCyclicProduct
import Mathlib.Tactic

/-! # Packing and reading bounded natural coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCyclicPack
open Finset

/-- Base b, least significant coefficient first. -/
def pack (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,u => u 0 + b * pack b n (fun i => u (i+1))

/-- Check k digits, asking for residue z at the first position and zero
at every subsequent position. -/
def check (q b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,r,z => r%b%q == z && check q b k (r/b) 0

variable {b n q : ℕ} {u : ℕ → ℕ}

theorem formula (b n : ℕ) (u : ℕ → ℕ) :
    pack b n u = ∑ i ∈ range n, u i * b^i := by
  induction n generalizing u with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,ih,sum_range_succ',mul_sum,pow_zero,mul_one,add_comm (u 0)]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem small (lim : ∀ i < n, u i < b) : pack b n u < b^n := by
  induction n generalizing u with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (u:=fun i => u (i+1)) (fun i hi => lim _ (by omega))
    have first := lim 0 (by omega)
    rw [pack,pow_succ']
    exact lt_of_lt_of_le (show _ < b * (pack b n (fun i => u (i+1)) + 1) by
      rw [mul_add,mul_one]; omega)
      (Nat.mul_le_mul_left b h)

theorem strict (pos : 0 < n) (lim : ∀ i < n, u i+1 < b) :
    pack b n u < b^n-1 := by
  cases n with
  | zero => omega
  | succ n =>
    have h := small (b:=b) (n:=n) (u:=fun i => u (i+1)) (fun i hi => by
      have := lim (i+1) (by omega)
      omega)
    have first := lim 0 (by omega)
    have e := Nat.mul_le_mul_left b (show pack b n (fun i => u (i+1))+1 ≤ b^n from h)
    rw [mul_add,mul_one] at e
    rw [pack,pow_succ']
    omega

theorem checked {z : ℕ} (lim : ∀ i < n, u i < b)
    (test : check q b n (pack b n u) z) :
    ∀ i < n, u i%q=if i=0 then z else 0 := by
  induction n generalizing u z with
  | zero => exact fun i hi => by omega
  | succ n ih =>
    have first := lim 0 (by omega)
    have hp : 0 < b := Nat.zero_lt_of_lt first
    simp only [check,pack,Bool.and_eq_true,beq_iff_eq,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt first,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt first,zero_add] at test
    rintro (_|i) hi
    · simpa only [ite_true] using test.1
    have e := ih (u:=fun i => u (i+1)) (z:=0) (fun i hi => lim _ (by omega)) test.2 i (by omega)
    simpa using e

#print axioms formula
#print axioms strict
#print axioms checked
end Proofs.Beal.VariableOrbitCyclicPack
