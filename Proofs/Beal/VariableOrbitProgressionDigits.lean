module

public import Proofs.Beal.VariableOrbitProgressionHarmonic
public import Proofs.Beal.VariableOrbitRayUnitFold
import Mathlib.Tactic

/-! # Periodic folded digits on a progression with p ≡ −1 modulo q

The step by q preserves a coordinate modulo q except at the wrap around p.
There the negative conductor residue turns the equation into the first
difference of the normalized binomial quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionDigits
open scoped Fin.CommRing
open VariableFoldedMatrix VariableUnits
open VariableOrbitRayUnitEquation (index)
open VariableOrbitRayUnitDual (nonzero)
open VariableOrbitRayUnitFold (vector position vector_neg)
open VariableOrbitProgressionHarmonic
noncomputable section
set_option maxHeartbeats 1150000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

def digit (q : ℕ) (j : Fin p) := tile q (j.val%q)

def C (q : ℕ) (x : ZMod p) : ZMod q := -harmonic q (x.val%q)

variable (large : q < p) (cls : (p:ZMod q) = -1) (odd : Odd q)
include large cls

omit hp in
theorem wrap (j : ℕ) : (p-q+j)%q = ((-1:ZMod q)+j).val := by
  rw [←ZMod.val_natCast, Nat.cast_add,Nat.cast_sub large.le,cls,ZMod.natCast_self,sub_zero]

include odd

theorem difference (j : Fin p) :
    (q:ℤ)*(digit q j - digit q (j-Fin.ofNat p q)) =
    folded q j - (if j=0 then 1 else 0) + (if j=Fin.ofNat p q then 1 else 0) := by
  simp only [folded_of_lt large,digit,←Fin.val_inj,Fin.val_zero,Fin.val_ofNat,Nat.mod_eq_of_lt large]
  by_cases lt : j.val < q
  · rw [Fin.val_sub,Fin.val_ofNat,Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt
      (show p-q+j.val < p by omega),wrap large cls,Nat.mod_eq_of_lt lt,ite_eq_right lt.ne]
    cases e : j.val with
    | zero =>
      rw [Nat.cast_zero,add_zero,ZMod.val_neg_of_ne_zero,ZMod.val_one,last odd]
      simp [tile]
    | succ n =>
      rw [Nat.cast_succ,add_comm (n:ZMod q),neg_add_cancel_left,
        ZMod.val_natCast_of_lt (by omega),step (by omega : n+1<q)]
      simp
  · have le : Fin.ofNat p q ≤ j := by
      rw [Fin.le_def,Fin.val_ofNat,Nat.mod_eq_of_lt large]
      omega
    have same : (j.val-q)%q=j.val%q := by
      rw [←ZMod.val_natCast,←ZMod.val_natCast q j.val,Nat.cast_sub (by omega),
        ZMod.natCast_self,sub_zero]
    rw [Fin.sub_val_of_le le,Fin.val_ofNat,Nat.mod_eq_of_lt large,same,sub_self,mul_zero,
      ite_eq_right (by have := hq.out.pos;omega : j.val≠0)]
    by_cases e : j.val=q
    · rw [e,Nat.choose_self,odd.neg_one_pow]
      simp
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,ite_eq_right e]
      ring

def data (large : q<p) (cls : (p:ZMod q) = -1) (odd : Odd q) : DigitData p q where
  d := digit q
  inv i := u (index i)⁻¹
  digit_eq := difference large cls odd
  inverse_eq i := by
    rw [←position,←map_mul,mul_inv_cancel₀ (nonzero i),map_one]

theorem coordinate (x : ZMod p) : vector (data large cls odd) x = C q x⁻¹ := by
  have e : (u x⁻¹).val = (x⁻¹).val := by
    rw [←ZMod.natCast_zmod_val (x⁻¹),map_natCast,Fin.val_natCast,ZMod.val_natCast]
  change (tile q ((u x⁻¹).val%q):ZMod q) = _
  rw [e,reduction (Nat.mod_lt _ hq.out.pos)]
  rfl

theorem even (x : ZMod p) : C q (-x) = C q x := by
  simpa only [coordinate large cls odd,inv_neg,inv_inv] using
    vector_neg (data large cls odd) large.ne odd x⁻¹

#print axioms difference
#print axioms data
#print axioms coordinate
#print axioms even

end
end Proofs.Beal.VariableOrbitProgressionDigits
