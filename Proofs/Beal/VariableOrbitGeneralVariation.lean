module

public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitGeneralIntervals
public import Proofs.Beal.VariableOrbitSafeOdd
import Mathlib.Tactic

/-! # Two explicit coordinates witness variation of each Jacobi row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralVariation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitGeneralIntervals (index)
open VariableOrbitUniversalCut (label prime_ne)
open VariableOrbitUniversalAlgebra (A B C)
open VariableOrbitProgressionConvolution (coeff_pack two_ne)
open VariableOrbitSafeOdd (atQ atQ_val)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "P" => ZMod p
local notation "F" => ZMod q

variable (lt : q<p)
include lt

theorem one : ∃ i : U, (label p q (i:P).val).val=1 := by
  let a := (-(p:F)).val
  have low : 0<a := ZMod.val_pos.mpr (neg_ne_zero.mpr (prime_ne lt.ne'))
  have hi : a<p := (ZMod.val_lt _).trans lt
  have nz : (a:P)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt low hi)
  refine ⟨Units.mk0 _ nz,?_⟩
  change (label p q (a:P).val).val=1
  rw [ZMod.val_natCast_of_lt hi,label]
  unfold a
  rw [ZMod.natCast_zmod_val,neg_mul_neg,inv_mul_cancel₀ (prime_ne lt.ne'),ZMod.val_one]

theorem zero : (label p q (atQ lt:P).val).val=0 := by
  rw [atQ_val,label,ZMod.natCast_self,mul_zero,ZMod.val_zero]

theorem real : ∃ i j, (C p q).coeff i^2 ≠ (C p q).coeff j^2 := by
  obtain ⟨i,hi⟩ := one lt
  refine ⟨i,atQ lt,?_⟩
  simp only [C,coeff_pack,VariableOrbitUniversalDigits.C,
    VariableOrbitProgressionHarmonic.harmonic,hi,zero lt,
    show Ico 1 (1+1)={(1:ℕ)} by decide,sum_singleton,Nat.cast_one,inv_one,mul_one,
    Nat.zero_add,Ico_self,sum_empty,mul_zero,zero_pow (by decide : 2≠0)]
  exact pow_ne_zero 2 (inv_ne_zero (prime_ne lt.ne'))

variable (odd : Odd q)
include odd

theorem base (cls : (p:F)≠1) : ∃ i j, (A p q).coeff i^2 ≠ (A p q).coeff j^2 := by
  refine ⟨1,atQ lt,?_⟩
  rw [A,coeff_pack,coeff_pack,atQ_val,Units.val_one,ZMod.val_one,Nat.cast_one,ZMod.natCast_self]
  intro e
  exact mul_ne_zero (pow_ne_zero 2 (two_ne odd)) (sub_ne_zero.mpr cls) (by linear_combination -e)

theorem mixed (t : ℕ) : ∃ i j, (B p q t).coeff i^2 ≠ (B p q t).coeff j^2 := by
  obtain ⟨i,hi⟩ := one lt
  refine ⟨i,atQ lt,?_⟩
  simp only [B,coeff_pack,VariableOrbitUniversalRows.partialSum,hi,zero lt,
    show Ico 1 (1+1)={(1:ℕ)} by decide,sum_singleton,Nat.cast_one,one_pow,mul_one,
    Nat.zero_add,Ico_self,sum_empty,mul_zero,zero_pow (by decide : 2≠0)]
  exact pow_ne_zero 2 (mul_ne_zero (two_ne odd) (pow_ne_zero _ (neg_ne_zero.mpr (prime_ne lt.ne'))))

#print axioms one
#print axioms real
#print axioms base
#print axioms mixed

end
end Proofs.Beal.VariableOrbitGeneralVariation
