module

public import Proofs.Beal.VariableOrbitSweepSlopeLift
import Mathlib.Tactic

/-! # Natural-number arithmetic for normalized slopes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepSlopeNat
open Finset VariableAwaySlope
set_option maxHeartbeats 1250000

def sub (q a b : ℕ) := (a+q^2-b%(q^2))%(q^2)

def choose (q k : ℕ) := q.factorial / (k.factorial*(q-k).factorial)

def low (q t k : ℕ) := choose q k * sub q (t^(k+1)) (t^(q-k))
def high (q t k : ℕ) := choose q k * sub q (t^k) (t^(q-k+1))

def scale (p q e t : ℕ) :=
  ((p^((q-1)*e)%(q^2))^p*(1+t^p))%(q^2)
def sumPow (p q t : ℕ) := (1+t)^p%(q^2)

def possible (p q e t : ℕ) : Bool :=
  let a := scale p q e t
  let b := sumPow p q t
  (a^q*b)%(q^2) == (b^q*a)%(q^2)

def good (q t : ℕ) : Bool := t==0 || t==1 || (1+t)%(q^2)==0

noncomputable section
variable {q k : ℕ} [hq : Fact q.Prime]
local notation "R" => ZMod (q^2)

theorem sub_cast (a b : ℕ) : (sub q a b:R) = (a:R)-(b:R) := by
  have le := (Nat.mod_lt b (show 0<q^2 from pow_pos hq.out.pos _)).le
  rw [sub,ZMod.natCast_mod,Nat.cast_sub (le.trans (Nat.le_add_left _ _)),
    Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_mod]

omit hq in
theorem choose_eq (lt : k≤q) : choose q k=q.choose k := by
  rw [choose,←Nat.choose_mul_factorial_mul_factorial lt,mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

theorem low_cast (t : ℕ) (lt : k≤q) :
    (low q t k:R) = (q.choose k:R)*((t:R)^(k+1)-(t:R)^(q-k)) := by
  rw [low,Nat.cast_mul,choose_eq lt,sub_cast,Nat.cast_pow,Nat.cast_pow]

theorem high_cast (t : ℕ) (lt : k≤q) :
    (high q t k:R) = (q.choose k:R)*((t:R)^k-(t:R)^(q-k+1)) := by
  rw [high,Nat.cast_mul,choose_eq lt,sub_cast,Nat.cast_pow,Nat.cast_pow]

theorem scale_cast (p q e t : ℕ) :
    (scale p q e t : ZMod (q^2)) = A p q e t := by
  simp only [scale,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,A]

theorem sumPow_cast (p q t : ℕ) :
    (sumPow p q t : ZMod (q^2)) = B p q t := by
  simp only [sumPow,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_add,Nat.cast_one,B]

theorem possible_of (p q e t : ℕ) (a : admissible p q e t) : possible p q e t := by
  simp only [possible,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,scale_cast,sumPow_cast]
  exact a

theorem allowed (q t : ℕ) (e : good q t) :
    (t:ZMod (q^2))=0 ∨ (t:ZMod (q^2))=1 ∨ 1+(t:ZMod (q^2))=0 := by
  simp only [good,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with (rfl|rfl)|v
  · exact .inl (Nat.cast_zero)
  · exact .inr (.inl Nat.cast_one)
  · right;right
    rw [←Nat.cast_one,←Nat.cast_add,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact v

#print axioms low_cast
#print axioms high_cast
#print axioms possible_of

end
end Proofs.Beal.VariableOrbitSweepSlopeNat
