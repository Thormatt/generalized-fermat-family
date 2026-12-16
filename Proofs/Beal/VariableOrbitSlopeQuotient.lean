module

public import Proofs.Beal.VariableOrbitProgressionHarmonic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Signed interior coefficients of the cross product

In both halves, after division by q, the denominator modulo q is the
index n itself. The numerators differ only by two fixed scalar factors.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeQuotient
open Finset VariableOrbitProgressionHarmonic
noncomputable section
set_option maxHeartbeats 1150000

variable {q n k : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

def π (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2≠0)) (ZMod q)

def lo (q : ℕ) (t : ZMod (q^2)) (k : ℕ) :=
  (↑(q.choose k/q : ℕ) : ZMod (q^2)) * (t^(k+1)-t^(q-k))

def hi (q : ℕ) (t : ZMod (q^2)) (k : ℕ) :=
  (↑(q.choose k/q : ℕ) : ZMod (q^2)) * (t^k-t^(q-k+1))

def part (q : ℕ) (t : ZMod (q^2)) (n : ℕ) :=
  if n<q then lo q t n else hi q t (n-q)

def A (u : Q) (low : Prop) [Decidable low] : Q := if low then 1 else -(u⁻¹)^2
def B (u : Q) (low : Prop) [Decidable low] : Q := if low then 1 else -u^2

theorem signed (pos : 0<k) (lt : k<q) :
    (↑(q.choose k/q : ℕ) : Q) = -(-1:Q)^k/(k:Q) := by
  have nk : (k:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)
  obtain _|k := k
  · omega
  have e := scaled lt
  rw [tile,sum_Ico_succ_top (show 1≤k+1 by omega),←tile,add_sub_cancel_left] at e
  have s := congrArg (Int.castRingHom Q) e
  simp only [map_mul,map_neg,map_pow,map_one,map_natCast,map_add,ZMod.natCast_self,zero_mul,
    add_zero] at s
  rw [eq_div_iff nk]
  apply mul_left_cancel₀ (pow_ne_zero (k+1) (neg_ne_zero.mpr (one_ne_zero : (1:Q)≠0)))
  rw [←mul_assoc,s,mul_neg,←mul_pow,neg_mul_neg,one_mul,one_pow]

theorem reflected (u : Q) (nu : u≠0) (le : k≤q) :
    u^(q-k)=u*(u⁻¹)^k := by
  rw [inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero _ nu),
    ←pow_add,Nat.sub_add_cancel le,ZMod.pow_card]

theorem formula (odd : Odd q) (t : R) (nu : π q t≠0) (pos : 0<n)
    (lt : n<2*q) (ne : n≠q) :
    π q (part q t n) = -(-1:Q)^n * π q t *
      ((π q t)^n*A (π q t) (n<q) - ((π q t)⁻¹)^n*B (π q t) (n<q)) / (n:Q) := by
  by_cases low : n<q
  · simp only [part,A,B,low,↓reduceIte,lo,map_mul,map_natCast,map_sub,map_pow,
      signed pos low,reflected _ nu low.le,pow_succ]
    ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  have kp : 0<k := by omega
  have kl : k<q := by omega
  simp only [part,A,B,low,↓reduceIte,Nat.add_sub_cancel_left,hi,map_mul,map_natCast,map_sub,
    map_pow,signed kp kl,pow_add,odd.neg_one_pow,ZMod.pow_card,Nat.cast_add,
    ZMod.natCast_self,zero_add]
  rw [reflected _ nu kl.le]
  have nk : (k:Q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt kp kl)
  field_simp
  ring

#print axioms signed
#print axioms formula

end
end Proofs.Beal.VariableOrbitSlopeQuotient
