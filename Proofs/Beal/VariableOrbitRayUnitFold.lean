module

public import Proofs.Beal.VariableFoldedMatrix
public import Proofs.Beal.VariableOrbitRayUnitDual
import Mathlib.Tactic

/-! # A folded binomial row at arbitrary residue degree

The cyclic differences of the digit vector are antisymmetric under
j ↦ q−j.  Since q generates the additive group modulo p, the digit
vector itself is even.  Its inverse-indexed row therefore gives the
same constant equation at both representatives of a real place.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitFold
open scoped Fin.CommRing
open Finset VariableUnits VariableFoldedMatrix VariableOrbitRayUnitEquation
open VariableOrbitRayUnitDual (value nonzero)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

omit hq in
theorem reflect (odd : Odd q) (j : Fin p) :
    folded q (Fin.ofNat p q-j) = -folded q j := by
  rw [folded,folded,← sum_range_reflect,← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  have le : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.add_sub_cancel,Nat.choose_symm le,Fin.ofNat_eq_cast,Fin.ofNat_eq_cast,
    Fin.ofNat_eq_cast,Nat.cast_sub le]
  simp only [sub_right_inj]
  have sign : (-1:ℤ)^(q-k) = -(-1:ℤ)^k := by
    have aux : (-1:ℤ)^(q-k) * (-1:ℤ)^k = -1 := by
      rw [←pow_add,Nat.sub_add_cancel le,odd.neg_pow,one_pow]
    have sq : (-1:ℤ)^k * (-1:ℤ)^k = 1 := by rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
    linear_combination (-1:ℤ)^k*aux - (-1:ℤ)^(q-k)*sq
  rw [sign,neg_mul]
  split <;> simp

variable (c : DigitData p q)

theorem step (odd : Odd q) (j : Fin p) :
    c.d j - c.d (-j) = c.d (j-Fin.ofNat p q) - c.d (-(j-Fin.ofNat p q)) := by
  have pos := c.digit_eq j
  have neg := c.digit_eq (Fin.ofNat p q-j)
  rw [reflect odd,sub_right_comm (Fin.ofNat p q) j,sub_self,zero_sub] at neg
  simp only [sub_eq_zero,sub_eq_self] at neg
  rw [neg_sub]
  have e : Fin.ofNat p q=j ↔ j=Fin.ofNat p q := eq_comm
  simp only [e] at neg
  apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.out.ne_zero)
  linear_combination pos + neg

theorem even (ne : q ≠ p) (odd : Odd q) (j : Fin p) : c.d j = c.d (-j) := by
  have loop (n : ℕ) : c.d ((n:Fin p)*Fin.ofNat p q) =
      c.d (-((n:Fin p)*Fin.ofNat p q)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [←sub_eq_zero,step c odd,Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right,
        ih,sub_self]
  have nz : (q:P) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out hq.out]
    exact Ne.symm ne
  let x : P := ZMod.finEquiv p j / (q:P)
  have rep : (x.val : Fin p)*Fin.ofNat p q = j := by
    apply (ZMod.finEquiv p).injective
    rw [Fin.ofNat_eq_cast,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ nz
  simpa only [rep] using loop x.val

def vector (a : P) : Q := c.d (u (a⁻¹))

theorem vector_neg (ne : q ≠ p) (odd : Odd q) (a : P) :
    vector c (-a) = vector c a := by
  rw [vector,vector,inv_neg,map_neg,←even c ne odd]

omit hq in
theorem position (i : J p) : u (index i) = VariableMatrix.index i := by
  rw [index,map_natCast]
  apply Fin.ext
  change ((↑(i.val+2:ℕ):Fin p).val) = i.val+2
  rw [← Fin.ofNat_eq_cast,Fin.val_ofNat,Nat.mod_eq_of_lt (by have := i.isLt;omega)]

omit hq in
theorem position_inv (j : J p) : u (index j)⁻¹ = c.inv j := by
  have k : u (index j) * c.inv j = 1 := by rw [position,c.inverse_eq]
  calc
    _ = u (index j)⁻¹ * (u (index j) * c.inv j) := by rw [k,mul_one]
    _ = _ := by rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (nonzero j),map_one,one_mul]

theorem column (a : P) (j : J p) :
    vector c (a*index j) - vector c a =
      (VariableMatrix.column c.d c.inv j (u a⁻¹) : Q) := by
  rw [vector,vector,mul_inv,map_mul,position_inv,VariableMatrix.column,Int.cast_sub]

theorem entry (i j : J p) :
    VariableMatrix.entry q c.d c.inv i j =
    (vector c ((index i)⁻¹*index j) - vector c (index i)⁻¹) -
    (vector c (1*index j) - vector c 1) := by
  rw [VariableMatrix.entry,column,column,inv_inv,position,inv_one,map_one]

#print axioms even
#print axioms entry

end
end Proofs.Beal.VariableOrbitRayUnitFold
