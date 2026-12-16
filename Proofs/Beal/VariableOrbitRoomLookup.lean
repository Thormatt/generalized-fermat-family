module

public import Proofs.Beal.VariableOrbitRoomLog
public import Proofs.Beal.VariableOrbitRoomUpper
import Mathlib.Tactic

/-! # Lookup of a canonical Jacobi histogram by a single carry -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomLookup
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomLog (hist character jacobi spec)
open VariableOrbitJacobi (J)
open VariableOrbitCompositeCharacter (divides)
variable {N ℓ : ℕ} [NeZero N] [large : Fact (1<N)] [hl : Fact ℓ.Prime]
    {r : ZMod ℓ} (hr : IsPrimitiveRoot r N)
local notation "U" => (ZMod N)ˣ
local notation "h" => (ℓ-1)/N

omit large in
include hr in
theorem pos : 0 < h :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) (divides hr)) (NeZero.pos N)

omit large [NeZero N] in
include hr in
theorem root (a : U) : (r^(a:ZMod N).val)^N=1 := by
  rw [pow_right_comm,hr.pow_eq_one,one_pow]

theorem reduction (a : U) (x : ZMod ℓ) :
    character hr (root hr a) x = x^(h*(a:ZMod N).val) := by
  by_cases nx : x = 0
  · rw [nx,MulChar.map_zero,zero_pow (mul_ne_zero (pos hr).ne'
      ((ZMod.val_ne_zero _).mpr a.ne_zero))]
  rw [VariableOrbitRoomLog.apply hr _ _ nx,pow_right_comm,spec hr x nx,pow_mul]

theorem other (a k : U) (x : ZMod ℓ) :
    (character hr (root hr a) ^ (k:ZMod N).val) x = x^(h*((k*a:U):ZMod N).val) := by
  rw [MulChar.pow_apply' _ ((ZMod.val_ne_zero _).mpr k.ne_zero)]
  by_cases nx : x = 0
  · rw [nx,MulChar.map_zero,zero_pow ((ZMod.val_ne_zero _).mpr k.ne_zero),
      zero_pow (mul_ne_zero (pos hr).ne' ((ZMod.val_ne_zero _).mpr (k*a).ne_zero))]
  rw [reduction,Units.val_mul,ZMod.val_mul,pow_mul x h,pow_mul x h,
    ←pow_eq_pow_mod _ (show (x^h)^N=1 by
      rw [←pow_mul,Nat.div_mul_cancel (divides hr),ZMod.pow_card_sub_one_eq_one nx]),
    Nat.mul_comm (k:ZMod N).val,pow_mul]

theorem lookup (a k : U) :
    J (hist hr k) (r^(a:ZMod N).val) = 0 ↔
      (a:ZMod N).val+((k*a:U):ZMod N).val < N := by
  have lt (j : U) : h*(j:ZMod N).val < ℓ-1 :=
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pos hr)).trans_eq (Nat.div_mul_cancel (divides hr))
  rw [jacobi hr (root hr a),jacobiSum]
  simp only [other,reduction]
  rw [VariableOrbitRoomUpper.iff (lt a) (lt (k*a)),←Nat.mul_add]
  exact (iff_of_eq (congrArg (fun d => h*((a:ZMod N).val+((k*a:U):ZMod N).val)<d)
    (Nat.div_mul_cancel (divides hr)).symm)).trans (Nat.mul_lt_mul_left (pos hr))

#print axioms lookup

end
end Proofs.Beal.VariableOrbitRoomLookup
