module

public import Proofs.Beal.VariableOrbitRayUnitFold
public import Proofs.Beal.VariableOrbitSweepSlopeSparse
import Mathlib.Tactic

/-! # Integral digits from an unsigned packed vector

The digit equations are invariant under translation by any common integer.
This permits nonnegative digits. Reflection is built into the indexing.
The exact equation at every index will be checked separately.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepDigit
open scoped Fin.CommRing
open VariableFoldedMatrix
open VariableOrbitRayUnitEquation (index)
open VariableOrbitRayUnitDual (nonzero)
open VariableOrbitRayUnitFold (vector position)

def lookup (base code i : ℕ) : ℕ := (code / base^i) % base

def digit (p base code i : ℕ) : ℕ := lookup base code (min i (p-i))

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && all f n

theorem each {f : ℕ → Bool} {n k : ℕ} (ok : all f n) (lt : k<n) : f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at ok
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with h|h
    · exact h.symm ▸ ok.1
    exact ih ok.2 h

noncomputable section
variable {p q base code : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

def Equation (p q base code : ℕ) [Fact p.Prime] : Prop :=
  ∀ j : Fin p, (q:ℤ)*((digit p base code j.val : ℤ) -
      digit p base code (j-Fin.ofNat p q).val) =
    folded q j - (if j=0 then 1 else 0) + (if j=Fin.ofNat p q then 1 else 0)

def data (h : Equation p q base code) : DigitData p q where
  d i := digit p base code i.val
  inv i := u (index i)⁻¹
  digit_eq := h
  inverse_eq i := by rw [←position,←map_mul,mul_inv_cancel₀ (nonzero i),map_one]

theorem coordinate (h : Equation p q base code) (x : ZMod p) :
    vector (data h) x = (digit p base code (x⁻¹).val : ZMod q) := by
  have e : (u x⁻¹).val = (x⁻¹).val := by
    rw [←ZMod.natCast_zmod_val (x⁻¹),map_natCast,Fin.val_natCast,ZMod.val_natCast]
  change (↑(↑(digit p base code (u x⁻¹).val : ℕ) : ℤ) : ZMod q) = _
  rw [e,Int.cast_natCast]

#print axioms data
#print axioms coordinate

end
end Proofs.Beal.VariableOrbitSweepDigit
