module

public import Proofs.Beal.VariableOrbitRayShiftInfinity
import Mathlib.Tactic

/-! # The single collision below p

For (p,q)=(5,3) the unramified infinity shift is zero and the
ramified infinity shift is one. The axis is visible.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftFive
open Finset VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRayShiftOrbit VariableOrbitRayShiftBinomial
open VariableOrbitRayShiftInfinity
noncomputable section
set_option maxHeartbeats 1400000

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [Field K] [Finite K] [CharP K 3] {w : K}

theorem five : D (5:W 3 K)=1 := by
  have e : delta (5:W 3 K) = -40 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by decide : 3≠0) : ((3:ℕ):W 3 K)≠0)
    rw [←spec,map_ofNat]
    norm_num
  have char : (3:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have two : (2:K) ≠ 0 := by
    have n := two_ne (K:=K) (q:=3) (by decide)
    rw [map_ofNat] at n;exact n
  have u : (5:K)=2 := by linear_combination char
  have v : (-40:K)=2^3 := by linear_combination -16*char
  rw [D,e,map_neg,map_ofNat,map_ofNat,u,v,div_self (pow_ne_zero _ two)]

omit [CharP K 3] [Finite K] in
theorem P3 (x : K) : P 3 x = x+x^2 := by
  rw [P,show Ico 1 3 = ({1,2}:Finset ℕ) by decide,sum_insert (by decide),sum_singleton,
    show entry 3 1=1 by decide,show entry 3 2=1 by decide,Nat.cast_one,pow_one,one_mul,one_mul]

variable (h : VariableAwayFields.Range 5 3) (odd : Odd 3) (hw : IsPrimitiveRoot w 5)

theorem infinity_value (br : Branch) (off : br≠.axis) :
    shift 3 (ρ 3 K (disk h br odd hw).E) = 2+correction 5 3 br := by
  have e := VariableOrbitRayShiftInfinity.clear h odd hw br off
  rw [F,P3,P3] at e
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hw.ne_one (by decide)).symm)
  have d : (1+w^3)*(1-w^3)=1-w := by
    linear_combination -w*hw.pow_eq_one
  rw [d] at e
  linear_combination e + (2-(correction 5 3 br:K)*w)*hw.pow_eq_one

theorem unramified : shift 3 (ρ 3 K (disk h .unramified odd hw).E) = 0 := by
  have scale : VariableOrbitRayShiftDouble.constant 5 3 .unramified = 1 := by
    change ((VariableRealUnit.scale 5 3):ℤ)=1
    rw [VariableRealUnit.scale,show (((5-1:ℕ)):ZMod 3)=1 by decide,inv_one,ZMod.val_one,
      Nat.cast_one]
  rw [infinity_value h odd hw .unramified (by decide),correction,scale,Int.cast_one]
  have d : D ((5:ℕ):W 3 K) = 1 := by simpa only [Nat.cast_ofNat] using (five (K:=K))
  rw [d,mul_one,show (2:K)+1=3 by ring]
  exact_mod_cast CharP.cast_eq_zero K 3

theorem ramified : shift 3 (ρ 3 K (disk h .ramified odd hw).E) = 1 := by
  rw [infinity_value h odd hw .ramified (by decide),correction,
    show VariableOrbitRayShiftDouble.constant 5 3 .ramified = -1 from rfl,Int.cast_neg,
    Int.cast_one,Nat.cast_ofNat,five]
  ring

theorem visible (br : Branch) : Shift h br odd hw ↔ br≠.unramified := by
  cases br with
  | axis =>
    exact iff_of_true
      (VariableOrbitRayShiftSmall.axis h odd hw (full_of_check (by decide)) (by decide))
      (by decide)
  | unramified => rw [Shift,unramified]
                  simp
  | ramified => rw [Shift,ramified];simp

#print axioms five
#print axioms unramified
#print axioms ramified
#print axioms visible
end
end Proofs.Beal.VariableOrbitRayShiftFive
