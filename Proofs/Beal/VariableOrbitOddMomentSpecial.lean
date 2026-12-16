module

public import Proofs.Beal.VariableOrbitOddMomentFloor
public import Proofs.Beal.VariableOrbitOddMomentCarry
import Mathlib.Tactic

/-! # A single half-interval test removes the singular residue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSpecial
open Finset VariableOrbitOddMoment VariableOrbitOddMomentPower
open VariableOrbitOddMomentLinear VariableOrbitOddMomentFloor
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]
    {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p) (hl : 2<q) (d : ZMod q)

include lt

theorem neg : Anti p (line p d) := by
  intro i hi
  rw [line,line,Nat.cast_sub (mem_Ico.mp hi).2.le]
  field_simp [p_ne lt]
  ring

omit lt hp in
theorem part_sum (h : ℕ) :
    pre (line p d) h = d * ((h:ZMod q)*(h+1)/p - h) := by
  induction h with
  | zero => simp [pre]
  | succ h ih =>
    unfold pre at *
    rw [sum_Ico_succ_top (Nat.succ_pos h),ih,line,Nat.cast_succ]
    ring

include hl in
theorem one_test (ne : (p:ZMod q) ≠ 1) (h : Test p (line p d)) : d=0 := by
  have u : Odd p := hp.out.odd_of_ne_two (by omega)
  have c := cut_zero hl (neg lt d) h lt (by decide : 0 < 2) u.coprime_two_left
  have a : Ico 1 2 = {1} := by decide
  rw [cuts,a,sum_singleton,mul_one,part_sum] at c
  have r : 2*(↑(p/2):ZMod q)+1=(p:ZMod q) := by
    have eq : 2*(p/2)+1=p := by have := Nat.odd_iff.mp u; omega
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod q) eq
  have n : (↑(p/2):ZMod q)≠0 := fun e => ne (by rw [←r,e,mul_zero,zero_add])
  apply (mul_eq_zero.mp c).resolve_right
  intro e
  have b := (div_eq_iff (p_ne lt)).mp (sub_eq_zero.mp e)
  apply pow_ne_zero 2 n
  linear_combination -b + (↑(p/2):ZMod q)*r

def Target (R : Type*) [Field R] [Algebra (ZMod q) R]
    (p : ℕ) [Fact p.Prime] (l d : ZMod q) : Prop :=
  ∃ F : ℕ → ZMod q, Reads R p l d F ∧ (Power R p F → ZeroDigit l d)

include hw hl in
theorem reduction (ne : (p:ZMod q) ≠ 1) (l : ZMod q)
    (regular : ∀ (_ : l≠0) (_ : l≠1), Test p
      (VariableOrbitOddMomentCarry.row (p % VariableOrbitOddMomentCarry.span q) l d) → ZeroDigit l d) :
    Target R p l d := by
  by_cases h : l=0
  · subst l
    refine ⟨pair p d,zero_reads lt d,fun power => ?_⟩
    exact ⟨zero_test lt d (VariableOrbitOddMomentPower.test hw lt power),Or.inl rfl⟩
  by_cases u : l=1
  · subst l
    refine ⟨_,one_reads lt d,fun power => ?_⟩
    exact ⟨one_test lt hl d ne (VariableOrbitOddMomentLabel.test
      (VariableOrbitOddMomentPower.test hw lt power)),Or.inr (Or.inl rfl)⟩
  have pa := (Nat.mod_modEq p (VariableOrbitOddMomentCarry.span q)).symm
  refine ⟨_,VariableOrbitOddMomentCarry.reads lt h u d pa,fun power => ?_⟩
  exact regular h u (VariableOrbitOddMomentPower.test hw lt power)

#print axioms one_test
#print axioms reduction

end
end Proofs.Beal.VariableOrbitOddMomentSpecial
