module

public import Proofs.Beal.VariableOrbitRayUnitFold
import Mathlib.Tactic

/-! # A closed real digit vector for right exponent five

For p congruent to −1 modulo 5, the cyclic difference equation has the
periodic integral solution 0, −1, 1, −1, 0. The comparison vector uses
the inverse residue as its coordinate.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFiveDigits
open scoped Fin.CommRing
open VariableFoldedMatrix VariableUnits
open VariableOrbitRayUnitEquation (index)
open VariableOrbitRayUnitDual (nonzero)
open VariableOrbitRayUnitFold (vector position)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

scoped instance five : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod 5
local notation "P" => ZMod p
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

def tile (r : ℕ) : ℤ := if r=2 then 1 else if r=1 ∨ r=3 then -1 else 0

def digit (j : Fin p) := tile (j.val%5)

def a (i : P) : F := i.val
def C (i : P) : F := a i ^ 2 * (a i + 1)^2

theorem mod_five (n : ℕ) : (tile (n%5):F) = (n:F)^2 * ((n:F)+1)^2 := by
  rw [←ZMod.natCast_mod n 5]
  have h := Nat.mod_lt n (by decide : 0 < 5)
  interval_cases n%5 <;> decide

variable (large : 5 < p) (cls : p%5=4)
include large cls

theorem difference (j : Fin p) :
    (5:ℤ)*(digit j - digit (j-Fin.ofNat p 5)) =
    folded 5 j - (if j=0 then 1 else 0) + (if j=Fin.ofNat p 5 then 1 else 0) := by
  simp only [folded_of_lt large,digit,←Fin.val_inj,Fin.val_zero,Fin.val_ofNat,Nat.mod_eq_of_lt large]
  by_cases lt : j.val < 5
  · rw [Fin.val_sub,Fin.val_ofNat,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt
      (show p-5+j.val < p by omega),show (p-5+j.val)%5 = (4+j.val)%5 by omega]
    interval_cases j.val <;> decide
  · have le : Fin.ofNat p 5 ≤ j := by
      rw [Fin.le_def,Fin.val_ofNat,Nat.mod_eq_of_lt large]
      omega
    rw [Fin.sub_val_of_le le,Fin.val_ofNat,Nat.mod_eq_of_lt large,
      show (j.val-5)%5=j.val%5 by omega,sub_self,mul_zero]
    by_cases e : j.val=5
    · rw [e]; decide
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,
        ite_eq_right (by omega : j.val≠0),ite_eq_right e]
      ring

def data (large : 5 < p) (cls : p%5=4) : DigitData p 5 where
  d := digit
  inv i := u (index i)⁻¹
  digit_eq := difference large cls
  inverse_eq i := by
    rw [←position,←map_mul,mul_inv_cancel₀ (nonzero i),map_one]

theorem coordinate (x : P) : vector (data large cls) x = C x⁻¹ := by
  have e : (u x⁻¹).val = (x⁻¹).val := by
    rw [←ZMod.natCast_zmod_val (x⁻¹),map_natCast,Fin.val_natCast,ZMod.val_natCast]
  change (tile ((u x⁻¹).val%5):F) = _
  rw [e,mod_five]
  rfl

#print axioms difference
#print axioms data
#print axioms coordinate

end
end Proofs.Beal.VariableOrbitFiveDigits
