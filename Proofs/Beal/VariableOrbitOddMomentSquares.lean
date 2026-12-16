module

public import Proofs.Beal.VariableOrbitOddMomentVariable
import Mathlib.Tactic

/-! # Squares at even and odd cuts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSquares
open Finset VariableOrbitOddMomentFloor VariableOrbitOddMomentLinear
open VariableOrbitOddMomentSpecial
set_option maxHeartbeats 750000

variable {p q H a : ℕ} [hq : Fact q.Prime]
    (d : ZMod q) (he : (p:ZMod q)=1)

include he

theorem square (n : ℕ) : pre (line p d) n = d * (n:ZMod q)^2 := by
  rw [part_sum,he,div_one]
  ring

theorem two (eq : p=H*a+1) (dv : q∣a) (ha : Odd a) {t : ℕ} (ht : t<H) :
    4 * (∑ b ∈ range 2, pre (line p d) (p*(2*t+b)/(2*H))) = d := by
  have z : (a:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have u : 2*(↑(a/2):ZMod q)+1=0 := by
    have h : 2*(a/2)+1=a := by have := Nat.odd_iff.mp ha; omega
    exact Eq.trans (by push_cast; rfl : (2*(↑(a/2):ZMod q)+1) = (↑(2*(a/2)+1):ZMod q))
      (by rw [h,z])
  rw [sum_range_succ,sum_range_one,Nat.add_zero,
    VariableOrbitOddMomentVariable.even eq ht,square d he,Nat.cast_mul,z,zero_mul,
    zero_pow (by decide : 2≠0),mul_zero,zero_add,square d he]
  rcases VariableOrbitOddMomentVariable.odd eq ht ha with e|e
  · rw [e,Nat.cast_add,Nat.cast_mul,z,zero_mul,zero_add]
    linear_combination d*(2*(↑(a/2):ZMod q)-1)*u
  · rw [e,Nat.cast_add,Nat.cast_add,Nat.cast_mul,z,zero_mul,zero_add,Nat.cast_one]
    linear_combination d*(2*(↑(a/2):ZMod q)+3)*u

theorem total (eq : p=H*a+1) (dv : q∣a) (ha : Odd a) :
    4 * cuts (line p d) p (2*H) = (H:ZMod q)*d := by
  rw [VariableOrbitOddMomentVariable.from_zero,VariableOrbitOddMomentVariable.rectangle,
    mul_sum,sum_congr rfl (fun _ ht => two d he eq dv ha (mem_range.mp ht)),
    sum_const,card_range,nsmul_eq_mul]

#print axioms square
#print axioms total

end Proofs.Beal.VariableOrbitOddMomentSquares
