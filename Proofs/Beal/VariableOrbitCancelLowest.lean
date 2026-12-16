module

public import Proofs.Beal.VariableOrbitCancelBase
import Mathlib.Tactic

/-! # The lowest power in the crossed shift polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelLowest
noncomputable section

open Finset Polynomial
open VariableCusp (Branch)
open VariableOrbitSweepVisibility (weight exponent coeff_eq)
open VariableOrbitCancelBase (cross part den limits)

variable {q a b : ℕ} [hq : Fact q.Prime]

theorem first (br : Branch) (pos : 0<a) :
    (part q br a).coeff a = (weight q br 1 : ZMod q) := by
  rw [part,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem 1 (mem_Ico.mpr ⟨le_rfl,hq.out.one_lt⟩)]
  · simp [exponent]
  intro i hi ne
  have more : 1 < exponent q br i := by
    have := (limits br hi).1
    have := (mem_Ico.mp hi).1
    omega
  exact ite_eq_right (show a < exponent q br i * a by
    simpa using Nat.mul_lt_mul_of_pos_right more pos).ne

theorem before (br : Branch) (lt : a<b) : (part q br b).coeff a = 0 := by
  rw [part,finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  rw [coeff_C_mul_X_pow]
  have pos := (mem_Ico.mp hi).1.trans (limits br hi).1
  exact ite_eq_right (lt.trans_le (Nat.le_mul_of_pos_left b pos)).ne

theorem lowest (br : Branch) (pos : 0<a) (lt : a<b) :
    (cross q br a b).coeff a = (weight q br 1 : ZMod q) := by
  have high : a < 2*q*a := by
    have := hq.out.pos
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < 2*q by omega) pos
  have higher := high.trans_le (Nat.mul_le_mul_left _ lt.le)
  simp only [cross,den,mul_sub,mul_one,coeff_sub,coeff_mul_X_pow',ite_eq_right high.not_ge,
    ite_eq_right higher.not_ge,first br pos,before br lt,sub_zero]

theorem ne (large : 2<q) (br : Branch) (pos : 0<a) (lt : a<b) :
    cross q br a b ≠ 0 := by
  have unit : VariableOrbitSweepVisibility.coeff q 1 = 1 := by
    rw [coeff_eq hq.out.one_le,VariableOrbitRayShiftBinomial.entry,Nat.choose_one_right,
      Nat.div_self hq.out.pos]
  have nt : (2:ZMod q) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) large
  intro h
  have eq := lowest (q:=q) br pos lt
  cases br <;> simp [h,weight,unit,nt] at eq

#print axioms lowest
#print axioms ne

end
end Proofs.Beal.VariableOrbitCancelLowest
