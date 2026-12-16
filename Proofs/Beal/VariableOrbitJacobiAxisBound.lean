module

public import Proofs.Beal.VariableOrbitJacobiAxisFixed
import Mathlib.Tactic

/-! # Reflection and size of the integral axis numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisBound
open Finset
open VariableOrbitJacobiAxisNumerator (piece term numerator)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

theorem partition {p a b : ℕ} (r : ℕ) (h : a+b=p) :
    piece r b+piece (p-r) a=((r:ℤ)-b)^2 := by
  rw [piece,piece,show p-r-a=b-r by omega]
  rcases le_total r b with e|e
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,Nat.cast_sub e]
    ring
  · rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,Nat.cast_sub e]
    ring

theorem opposite {p r a b : ℕ} (hr : r≤p) (h : a+b=p) :
    (r:ℤ)^2*((b:ℤ)-a)+p*(piece r b-piece r a)=
    ((p-r:ℕ):ℤ)^2*((b:ℤ)-a)+p*(piece (p-r) b-piece (p-r) a) := by
  rw [Nat.cast_sub hr]
  have sum : (a:ℤ)+b=p := by exact_mod_cast h
  linear_combination (p:ℤ)*(partition r h)-(p:ℤ)*(partition r ((add_comm b a).trans h))
    + (p:ℤ)*((b:ℤ)-a)*sum

variable {p d : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p

theorem reflect {r : ℕ} (hr : r≤p) (x : P) : term r x=term (p-r) x := by
  by_cases nx : x=0
  · simp [term,nx]
  have : NeZero x := ⟨nx⟩
  apply opposite hr
  rw [ZMod.val_neg_of_ne_zero x,Nat.add_sub_of_le x.val_lt.le]

def short (a : P) : ℕ := min a.val (p-a.val)

theorem shorten (a x : P) : term a.val x=term (short a) x := by
  unfold short
  rcases le_total a.val (p-a.val) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,reflect a.val_lt.le]

theorem lower {a b r : ℕ} (h : a≤b) : piece r b≤piece r a := by
  unfold piece
  gcongr

omit hp in
theorem size_pair {a b : ℕ} (r : ℕ) (h : a≤b) (hb : b≤p) :
    |(r:ℤ)^2*((b:ℤ)-a)+p*(piece r b-piece r a)|≤p*(r:ℤ)^2 := by
  have v : 0≤piece r b := sq_nonneg _
  have w : piece r a≤(r:ℤ)^2 := by unfold piece;gcongr;exact Nat.sub_le _ _
  have e := lower (r:=r) h
  have t : 0≤(b:ℤ)-a := by omega
  have u : (b:ℤ)-a≤p := by omega
  have m := mul_le_mul_of_nonneg_left u (sq_nonneg (r:ℤ))
  have z := mul_nonneg (sq_nonneg (r:ℤ)) t
  have k := mul_le_mul_of_nonneg_left e (Int.natCast_nonneg p)
  have l := mul_le_mul_of_nonneg_left w (Int.natCast_nonneg p)
  have j := mul_nonneg (Int.natCast_nonneg p) v
  rw [abs_le]
  constructor <;> linarith

theorem size (r : ℕ) (x : P) : |term r x|≤p*(r:ℤ)^2 := by
  rcases le_total x.val (-x).val with h|h
  · exact size_pair r h (-x).val_lt.le
  rw [←abs_neg,term,neg_add,←mul_neg,←mul_neg,neg_sub,neg_sub]
  exact size_pair r h x.val_lt.le

theorem bound (d : ℕ) (a y : P) :
    (numerator d a y).natAbs ≤ p * (d * short a ^ 2) := by
  rw [←Int.ofNat_le,Int.natCast_natAbs,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,numerator]
  calc
    _ ≤ ∑ j ∈ range d, |term a.val (y/a^j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range d, (p:ℤ)*(short a:ℤ)^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [shorten]
      exact size _ _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

#print axioms opposite
#print axioms reflect
#print axioms shorten
#print axioms size
#print axioms bound
end
end Proofs.Beal.VariableOrbitJacobiAxisBound
