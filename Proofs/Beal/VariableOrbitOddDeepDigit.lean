module

public import Proofs.Beal.VariableOrbitSlopeCarry
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # The signed Fermat digit in the adaptive cuts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepDigit
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "R" => ZMod (q^2)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCarry (δ product spec)
/-- The class of (j^q − j)/q for the indicated integer, reduced modulo q. -/
def raw (q k : ℕ) : ZMod q := δ q (k : ZMod (q^2))

def digit (x : F) : F := raw q x.val

theorem raw_mul (x y : ℕ) :
    raw q (x*y) = raw q x * y + (x:F) * raw q y := by
  rw [raw, Nat.cast_mul, product, map_natCast, map_natCast]
  rfl

theorem complement (hl : 3<q) {x y n : ℕ} (eq : x+y=q*n) :
    raw q x + raw q y = -(n:F) := by
  have e : (x:R) + y = (q:R)*n := by exact_mod_cast congrArg (Nat.cast : ℕ → R) eq
  have r := congrArg (π q) e
  rw [map_add, map_mul,map_natCast,map_natCast,map_natCast,ZMod.natCast_self,zero_mul] at r
  have f : (x:R)^q = (-(y:R))^q := by
    apply VariableSlope.pow_eq
    change π q (x:R) = π q (-(y:R))
    rw [map_neg,map_natCast,map_natCast]
    exact eq_neg_of_add_eq_zero_left r
  rw [(hq.out.odd_of_ne_two (by omega)).neg_pow] at f
  unfold raw δ
  rw [← map_add,← map_natCast (π q) n,← map_neg,← sub_eq_zero, ← map_sub]
  apply VariableSlope.red_zero.mp
  rw [mul_sub,mul_add,spec,spec,mul_neg,f]
  linear_combination -e

theorem reflect (hl : 3<q) {x : F} (nx : x≠0) :
    digit x + digit (-x) = -1 := by
  let _ : NeZero x := ⟨nx⟩
  rw [digit,digit,ZMod.val_neg_of_ne_zero x]
  simpa using complement hl (x:=x.val) (y:=q-x.val) (n:=1)
    (by rw [Nat.add_sub_of_le x.val_lt.le,mul_one])

#print axioms reflect

end
end Proofs.Beal.VariableOrbitOddDeepDigit
