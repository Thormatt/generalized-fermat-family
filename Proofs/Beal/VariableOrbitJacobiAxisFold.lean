module

public import Proofs.Beal.VariableOrbitJacobiAxisProfile
import Mathlib.Tactic

/-! # Sum of squares on signed Frobenius cosets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisFold
open Finset VariableOrbitJacobiAxisProfile
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def mark (q d : ℕ) (a y : P) : ZMod q := if y^d=a^d then 1 else 0

def score (q d : ℕ) (y : P) : ZMod q :=
  ∑ t ∈ range q, (t:ZMod q)^2*(mark q d (-(t:P)) y - mark q d (t:P) y)

theorem even (h : Even d) (y : P) : score q d y=0 := by
  simp only [score,mark,h.neg_pow,sub_self,mul_zero,sum_const_zero]

variable [NeZero d] (per : IsPrimitiveRoot (q:ZMod p) d)
include per

theorem count {a : P} (na : a≠0) (y : P) :
    (∑ j ∈ range d, if y=a*(q:P)^j then (1:Q) else 0)=mark q d a y := by
  unfold mark
  split
  next e =>
    have h : (y/a)^d=1 := by rw [div_pow,e,div_self (pow_ne_zero _ na)]
    obtain ⟨k,hk,eq⟩ := per.eq_pow_of_pow_eq_one h
    have ek : y=a*(q:P)^k := by rw [eq,mul_div_cancel₀ _ na]
    rw [sum_eq_single_of_mem k (mem_range.mpr hk),ite_eq_left ek]
    intro j hj ne
    exact ite_eq_right (fun r => ne (per.pow_inj (mem_range.mp hj) hk
      (mul_left_cancel₀ na (r.symm.trans ek))))
  next e =>
    refine sum_eq_zero fun j _ => ite_eq_right fun r => e ?_
    rw [r,mul_pow,pow_right_comm,per.pow_eq_one,one_pow,mul_one]

theorem diff (a y : P) :
    (∑ j ∈ range d, pulse q (a*(q:P)^j) y)=mark q d (-a) y - mark q d a y := by
  by_cases na : a=0
  · simp [na,pulse]
  simp only [pulse,sum_sub_distrib,←neg_mul]
  rw [count per (neg_ne_zero.mpr na),count per na]

theorem folded (y : P) : vector q d y=score q d y := by
  simp only [vector,packet]
  rw [sum_comm]
  simp only [←mul_sum,diff per,score]

theorem trace_zero {K : Type*} [Field K] [Finite K] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ne : p≠q) (deg : Module.finrank (ZMod q) K=d) :
    (∀ i : P, VariableOrbitRayAxisOrbit.traced q w i=0) ↔ ∀ y : P, score q d y=0 := by
  rw [iff_zero hw ne,deg]
  simp only [folded per]

#print axioms even
#print axioms count
#print axioms diff
#print axioms folded
#print axioms trace_zero
end
end Proofs.Beal.VariableOrbitJacobiAxisFold
