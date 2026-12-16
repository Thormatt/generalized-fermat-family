module

public import Proofs.Beal.VariableOrbitRaySlopeNat
import Mathlib.Tactic.Ring

/-! # Natural modular powers for the slope verifier

The binary routine works for all exponents. At 2359873 a short fixed
addition chain can exploit the identity q = 9 * 64 * (64² + 1) + 1.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeMod
open VariableOrbitRaySlopeNat

def digits (m n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, e =>
    let a := digits m n i (e/2)
    (a^2 * n^(e%2))%m

def binary (q n : ℕ) := digits (q^2) n (q.log2+1) q

private theorem digits_eq (m n i e : ℕ) (h : e < 2^i) :
    (digits m n i e : ZMod m) = (n : ZMod m)^e := by
  induction i generalizing e with
  | zero =>
    rw [pow_zero] at h
    rw [digits,Nat.cast_one,show e = 0 by omega,pow_zero]
  | succ i ih =>
    rw [pow_succ] at h
    rw [digits,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      ih _ (by omega),← pow_mul,← pow_add, show e/2*2+e%2=e by omega]

theorem binary_spec (q : ℕ) : Spec q (binary q) :=
  fun n => digits_eq _ n _ _ Nat.lt_log2_self

def fast (q A B n : ℕ) : ℕ :=
  let m := q^2
  let a := n^A % m
  let b := ((a^B%m)^B)%m
  ((((a*b)%m)^B)%m*n)%m

theorem fast_spec {q A B : ℕ} (eq : q=A*B*(B^2+1)+1) : Spec q (fast q A B) := by
  intro n
  simp only [fast,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_succ]
  congr 1
  apply Eq.trans _ eq.symm
  ring

theorem fast_big : Spec 2359873 (fast 2359873 9 64) :=
  fast_spec (by decide)

end Proofs.Beal.VariableOrbitRaySlopeMod

#print axioms Proofs.Beal.VariableOrbitRaySlopeMod.binary_spec
#print axioms Proofs.Beal.VariableOrbitRaySlopeMod.fast_big
