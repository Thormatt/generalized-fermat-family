module

public import Proofs.Beal.VariableOrbitOddDeepDigit
import Mathlib.Tactic

/-! # The rounding term as an ordinary Fermat digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepCeil
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit
theorem decompose (n h : ℕ) :
    n*h + (-(n:F)*h).val = q*((n*h+q-1)/q) := by
  let m := (n*h+q-1)/q
  have hp := hq.out.pos
  have h1 := Nat.div_add_mod (n*h+q-1) q
  have h2 := Nat.mod_lt (n*h+q-1) hp
  have hi : n*h ≤ q*m := by unfold m; omega
  have lo : q*m-n*h < q := by unfold m; omega
  have val : (↑(q*m-n*h : ℕ) : F) = -(n:F)*h := by
    rw [Nat.cast_sub hi,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_sub,neg_mul]
  rw [←val,ZMod.val_natCast_of_lt lo, Nat.add_sub_of_le hi]

theorem rounding (hl : 3<q) (n h : ℕ) :
    (↑((n*h+q-1)/q : ℕ) : F) =
      -digit (-(n:F)*(h:F)) - (h:F)*raw q n - (n:F)*raw q h := by
  have v := complement hl (decompose n h)
  rw [raw_mul] at v
  unfold digit
  linear_combination v

theorem exponential {l : F} (nl : l≠0) {h : ℕ} (dh : q-1∣h) (n : ℕ) :
    l^((n*h+q-1)/q) = l^(-(n:F)*h).val := by
  have w : l^h = 1 := by
    obtain ⟨b,rfl⟩ := dh
    rw [pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow]
  have e := congrArg (l^·) (decompose (q:=q) n h)
  rw [pow_add,pow_mul',w,one_pow,one_mul,pow_mul,ZMod.pow_card] at e
  exact e.symm

#print axioms rounding
#print axioms exponential

end
end Proofs.Beal.VariableOrbitOddDeepCeil
