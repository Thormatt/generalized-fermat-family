module

public import Proofs.Beal.VariableOrbitShiftRealGrid
public import Proofs.Beal.VariableOrbitBernoulliReal
import Mathlib.Tactic

/-! # Summing three mixed intervals against inverse residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealSum
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt)
open VariableOrbitCompositeMixed (lower)
open VariableOrbitUniversalCut (scale label)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

open VariableOrbitShiftRealLabel (hit mark)
open VariableOrbitShiftRealGrid (twice)
open VariableOrbitBernoulliReal (last inverse)
open VariableOrbitUniversalAlgebra (C)
open VariableOrbitProgressionConvolution (coeff_pack two_ne)

variable (h : p≠q)

def weight (b : V) : Q := ((scale h*b:V):Q)⁻¹

theorem constant (odd : Odd q) : ∑ b : V, weight h b = 0 := by
  have big : 2<q := by obtain ⟨n,e⟩ := odd; have := hq.out.two_le; omega
  have e : (∑ b : V, (b:Q)⁻¹) = 0 := by
    simp only [show ∀ b : V, (b:Q)⁻¹=(b:Q)^(q-2) from fun b => (last b.ne_zero).symm]
    rw [FiniteField.sum_pow_units,ZMod.card,
      ite_eq_right (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
  exact (Equiv.sum_comp (Equiv.mulLeft (scale h)) (fun a : V => (a:Q)⁻¹)).trans e

theorem first (i : U) :
    (∑ b : V, (hit i b:Q) * weight h b) = -(C p q).coeff i := by
  have term (b : V) : (hit i b:Q)*weight h b = -(p:Q)⁻¹ *
      (if (b:Q).val ≤ (label p q (i:P).val).val then (b:Q)^(q-2) else 0) := by
    rw [weight,Units.val_mul,show (scale h:Q)= -(p:Q) from rfl,
      mul_inv,inv_neg,last b.ne_zero]
    unfold hit mark
    split <;> simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,mul_zero]
  simp only [term,←mul_sum,VariableOrbitProgressionSum.one (label p q (i:P).val).val_lt]
  rw [C,coeff_pack,VariableOrbitUniversalDigits.C,neg_mul,←inverse]
  rfl

theorem double (odd : Odd q) (i : U) :
    (∑ b : V, (hit i (twice odd*b):Q) * weight h b) = -2*(C p q).coeff i := by
  rw [neg_mul,←mul_neg,←first h i,←Equiv.sum_comp (Equiv.mulLeft (twice odd))
    (fun b : V => (hit i b:Q)*weight h b),mul_sum]
  apply sum_congr rfl
  intro b _
  have e : (2:Q)*weight h (twice odd*b)=weight h b := by
    rw [weight,weight,show scale h * (twice odd*b)=twice odd*(scale h*b)
      from mul_left_comm _ _ _,Units.val_mul,show (twice odd:Q)=2 from rfl,
      mul_inv,←mul_assoc,mul_inv_cancel₀ (two_ne odd),one_mul]
  rw [mul_left_comm]
  exact congrArg ((hit i (twice odd*b):Q)*·) e.symm

#print axioms constant
#print axioms first
#print axioms double

end
end Proofs.Beal.VariableOrbitShiftRealSum
