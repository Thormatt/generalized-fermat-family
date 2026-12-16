module

public import Proofs.Beal.VariableOrbitUniversalFold
import Mathlib.Tactic

/-! # Harmonic coordinates of a folded digit vector for all distinct primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalDigits
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open scoped Fin.CommRing
open VariableFoldedMatrix VariableUnits
open VariableOrbitRayUnitEquation (index)
open VariableOrbitRayUnitDual (nonzero)
open VariableOrbitRayUnitFold (vector position vector_neg)
open VariableOrbitProgressionHarmonic (harmonic)
open VariableOrbitUniversalPrimitive (primitive mod_primitive)
open VariableOrbitUniversalCut (label)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

def C (q : ℕ) [Fact q.Prime] (x : ZMod p) : ZMod q :=
  (p:ZMod q)⁻¹ * harmonic q (label p q x.val).val

variable (h : p≠q) (odd : Odd q)
include h odd

def data (h : p≠q) (odd : Odd q) : DigitData p q where
  d j := primitive p q j.val
  inv i := u (index i)⁻¹
  digit_eq := VariableOrbitUniversalFold.difference h odd
  inverse_eq i := by
    rw [←position,←map_mul,mul_inv_cancel₀ (nonzero i),map_one]

theorem coordinate (x : ZMod p) : vector (data h odd) x = C q x⁻¹ := by
  have e : (u x⁻¹).val = (x⁻¹).val := by
    rw [←ZMod.natCast_zmod_val (x⁻¹),map_natCast,Fin.val_natCast,ZMod.val_natCast]
  change (primitive p q (u x⁻¹).val:ZMod q) = _
  rw [e,mod_primitive]
  rfl

theorem even (x : ZMod p) : C q (-x) = C q x := by
  simpa only [coordinate h odd,inv_neg,inv_inv] using
    vector_neg (data h odd) h.symm odd x⁻¹

#print axioms data
#print axioms coordinate
#print axioms even

end
end Proofs.Beal.VariableOrbitUniversalDigits
