module

public import Proofs.Beal.VariableOrbitChainSign
import Mathlib.Tactic

/-! # The exact number of residue classes supporting both quadratic signs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitChainSign (Avoid)
variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "χ" => quadraticChar (ZMod q)

def Good (x : Q) : Prop := Avoid x ∧ χ x=1 ∧ χ 2 * χ (x+1)= -1
instance (x : Q) : Decidable (Good x) := by unfold Good Avoid;infer_instance

def classes (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ.filter Good

variable (large : 7≤q)
include large

theorem corr : ∑ x : Q, χ x * χ (x+1) = -1 := by
  have point (x : Q) : χ x * χ (x+1) = χ (x⁻¹+1) - if x=0 then 1 else 0 := by
    by_cases z : x=0
    · simp [z]
    rw [ite_eq_right z,sub_zero,←map_mul,
      show x*(x+1)=x^2*(x⁻¹+1) by field_simp;ring,
      map_mul,quadraticChar_sq_one' z,one_mul]
  let e : Q ≃ Q := ⟨fun x => x⁻¹+1,fun x => (x-1)⁻¹,by intro x;simp,by intro x;simp⟩
  have perm : ∑ x : Q, χ (x⁻¹+1) = ∑ x : Q, χ x := Equiv.sum_comp e χ
  simp only [point,sum_sub_distrib,perm,
    quadraticChar_sum_zero (F:=Q) (by rw [ringChar.eq Q q];omega),
    sum_ite_eq',mem_univ,ite_true,zero_sub]

theorem mass : ∑ x : Q, (1+χ x)*(1-χ 2*χ (x+1)) = (q:ℤ)+χ 2 := by
  have zero := quadraticChar_sum_zero (F:=Q) (by rw [ringChar.eq Q q];omega)
  have perm : ∑ x : Q, χ (x+1) = 0 := (Equiv.sum_comp (Equiv.addRight (1:Q)) χ).trans zero
  have point (x : Q) : (1+χ x)*(1-χ 2*χ (x+1)) =
      1+χ x-χ 2*χ (x+1)-χ 2*(χ x*χ (x+1)) := by ring
  simp only [point,sum_sub_distrib,sum_add_distrib,←mul_sum,corr large,zero,perm,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem count :
    4*((classes q).card:ℤ) = (q:ℤ)-3+2*χ 2-χ (-3)*(1-χ (-1)) := by
  have n2 : (2:Q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have n3 : (3:Q)≠0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have sep : (-3:Q)≠ -1 := by intro e;exact n2 (by linear_combination -e)
  have point (x : Q) : (1+χ x)*(1-χ 2*χ (x+1)) =
      (if Good x then 4 else 0) + (if x=0 then 1-χ 2 else 0) +
      (if x= -1 then 1+χ (-1) else 0) +
      (if x= -3 then (1+χ (-3))*(1-χ (-1)) else 0) := by
    by_cases z : x=0
    · simp [z,Good,Avoid,n3]
    by_cases a : x= -1
    · simp [a,Good,Avoid,sep.symm]
    by_cases b : x= -3
    · have e : χ 2*χ (-2) = χ (-1) := by
        rw [←map_mul,show (2:Q)* -2= -1*2^2 by ring,map_mul,quadraticChar_sq_one' n2,mul_one]
      rw [b,show (-3:Q)+1= -2 by ring,e]
      simp [Good,Avoid,n3,sep]
    have nn : x+1≠0 := by rwa [Ne,add_eq_zero_iff_eq_neg]
    rcases quadraticChar_dichotomy z with u|u <;>
      rcases quadraticChar_dichotomy n2 with v|v <;>
      rcases quadraticChar_dichotomy nn with w|w <;>
      norm_num [Good,Avoid,z,a,b,u,v,w]
  have total := mass large
  simp only [point,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at total
  rw [←sum_filter,sum_const,nsmul_eq_mul] at total
  unfold classes
  linarith

theorem lower : q≤4*(classes q).card+7 ∧ (classes q).Nonempty := by
  have n2 : (2:Q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have n3 : (3:Q)≠0 := by
    rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have c := count large
  have atSeven : q=7 → χ 2=1 := by
    rintro rfl
    have e : (7:ZMod 7)=0 := by exact_mod_cast ZMod.natCast_self 7
    rw [show (2:ZMod 7)=3^2 by linear_combination -e]
    exact quadraticChar_sq_one' n3
  rw [←card_pos]
  rcases quadraticChar_dichotomy n2 with a|a <;>
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr n3) with b|b <;>
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α:=Q))) with e|e <;>
    rw [a,b,e] at c <;> norm_num at c <;> omega

#print axioms lower
#print axioms corr
#print axioms mass
#print axioms count

end
end Proofs.Beal.VariableOrbitResidueCount
