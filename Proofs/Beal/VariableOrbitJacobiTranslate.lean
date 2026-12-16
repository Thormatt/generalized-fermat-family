module

public import Proofs.Beal.VariableOrbitJacobiRowTest
public import Proofs.Beal.VariableOrbitRayOddCorrelation
import Mathlib.Tactic

/-! # The two residue rows of the signed Frobenius subgroup indicator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiTranslate
open Finset
open VariableOrbitJacobiRowTest (row)
open VariableOrbitRayFourier (residue oddPart)
open VariableOrbitRayOrbitSum (orbit)
open VariableOrbitRayOddCorrelation (corr)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

def member (q d : ℕ) (x : U) : ZMod q := if (x:P)^d=1 then 1 else 0

def signed (q d : ℕ) (x : U) : ZMod q := member q d x - member q d (-x)

theorem neg (x : U) : signed q d (-x)= -signed q d x := by
  rw [signed,signed,neg_neg,neg_sub]

omit hq in
theorem symmetric (x : U) : signed q d x⁻¹=signed q d x := by
  simp only [signed,member,←inv_neg,Units.val_inv_eq_inv_val,inv_pow,inv_eq_one]

theorem select [NeZero d] (per : IsPrimitiveRoot (q:P) d) (x : U) :
    member q d x = ∑ j ∈ range d, if (x:P)=(q:P)^j then (1:Q) else 0 := by
  unfold member
  split
  next e =>
    obtain ⟨k,hk,ek⟩ := per.eq_pow_of_pow_eq_one e
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · rw [ite_eq_left ek.symm]
    intro i hi ne
    exact ite_eq_right (fun e => ne (per.pow_inj (mem_range.mp hi) hk (e.symm.trans ek.symm)))
  next e =>
    symm
    refine sum_eq_zero fun i _ => ite_eq_right fun eq => e ?_
    rw [eq,pow_right_comm,per.pow_eq_one,one_pow]

theorem translate [NeZero d] (per : IsPrimitiveRoot (q:P) d) (x : U) :
    row (member q d) x = ∑ j ∈ range d, residue q ((x:P)/(q:P)^j) := by
  simp only [row,select per,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have nz := pow_ne_zero j (per.ne_zero (NeZero.ne d))
  let t := Units.mk0 ((x:P)/(q:P)^j) (div_ne_zero x.ne_zero nz)
  have hit (i : U) : ((x/i:U):P)=(q:P)^j ↔ i=t := by
    rw [Units.val_div_eq_div_val,div_eq_iff i.ne_zero]
    constructor
    · intro e
      apply Units.ext
      exact (eq_div_iff nz).mpr (by rw [mul_comm];exact e.symm)
    · rintro rfl
      exact (mul_div_cancel₀ _ nz).symm
  simp only [hit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem first [NeZero d] (per : IsPrimitiveRoot (q:P) d) (x : U) :
    row (signed q d) x=orbit q d (x:P) := by
  simp only [row,signed,mul_sub,sum_sub_distrib,←neg_div]
  rw [←row,←row,translate per,translate per]
  simp only [orbit,oddPart,Units.val_neg,neg_div,sum_sub_distrib]

theorem second [NeZero d] (per : IsPrimitiveRoot (q:P) d) (x : U) :
    row (row (signed q d)) x=corr q d (x:P) := by
  rw [row,corr]
  apply Fintype.sum_of_injective (fun i : U => (i:P)) Units.val_injective
  · intro i ni
    have zi : i=0 := by
      by_contra nz
      exact ni ⟨Units.mk0 i nz,rfl⟩
    simp [zi,residue]
  intro i
  rw [first per,Units.val_div_eq_div_val]

#print axioms neg
#print axioms symmetric
#print axioms select
#print axioms translate
#print axioms first
#print axioms second
end
end Proofs.Beal.VariableOrbitJacobiTranslate
