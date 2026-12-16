module

public import Proofs.Beal.VariableOrbitSlopePeriod
public import Proofs.Beal.VariableOrbitSlopeResidue
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Trace polynomials for the interior columns

For 1 ≤ k < q, the low coefficient uses Uₖ and the high coefficient
uses Uₖ₋₁. Both carry the same signed binomial quotient.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeTrace
open Polynomial Finset VariableCrossBuckets
open VariableOrbitSlopeQuotient (π part hi lo reflected)
open VariableOrbitSlopePeriod (clip value)
open VariableOrbitSlopeChebyshev (trace nonzero)
noncomputable section
set_option maxHeartbeats 1200000

def active (p q : ℕ) : Finset ℕ :=
  (range p).filter (fun i => 0 < i ∧ q%p≠i ∧ (2*q)%p≠i)

def piece (q n : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  let k := if n<q then n else n-q
  C (↑(q.choose k/q:ℕ):ZMod q) * clip q (if n<q then k else k-1)

def column (p q i : ℕ) [Fact q.Prime] : (ZMod q)[X] :=
  ∑ n ∈ range (2*q), if n%p=i then piece q n else 0

variable {p q n i : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

theorem small (odd : Odd q) (p i : ℕ) : (column p q i).natDegree ≤ (q-5)/2 := by
  apply natDegree_sum_le_of_forall_le
  intro n _
  split
  · exact (natDegree_C_mul_le _ _).trans (VariableOrbitSlopePeriod.small q _ odd)
  simp

theorem term (odd : Odd q) (t : R) (nz : π q t≠0) (lt : n<2*q) (ne : n≠q) :
    π q (part q t n) =
      (π q t * (π q t-(π q t)⁻¹)) * (piece q n).eval (trace (π q t)) := by
  by_cases low : n<q
  · simp only [piece,part,lo,low,↓reduceIte,map_mul,map_natCast,map_sub,map_pow,eval_mul,eval_natCast]
    rw [pow_succ,reflected _ nz low.le]
    linear_combination -π q t * (↑(q.choose n/q:ℕ):Q) * (value odd nz low)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  obtain _|k := k
  · omega
  have kl : k<q := by omega
  simp only [piece,part,hi,low,↓reduceIte,Nat.add_sub_cancel_left,Nat.add_sub_cancel,
    map_mul,map_natCast,map_sub,map_pow,eval_mul,eval_natCast]
  rw [show q-(k+1)+1=q-k by omega,pow_succ,reflected _ nz kl.le]
  linear_combination -π q t * (↑(q.choose (k+1)/q:ℕ):Q) * (value odd nz kl)

theorem root (odd : Odd q) (t : R) (nz : π q t≠0) (ne : π q t≠1)
    (neg : π q t≠ -1) (j : i ∈ active p q) (z : bucket p q t i=0) :
    (column p q i).eval (trace (π q t))=0 := by
  obtain ⟨_,pos,mid,last⟩ := mem_filter.mp j
  rw [VariableOrbitSlopeResidue.wrap t pos mid last] at z
  have e : π q (∑ n ∈ range (2*q), if n%p=i then part q t n else 0)=0 :=
    VariableSlope.red_zero.mp z
  rw [map_sum] at e
  apply mul_left_cancel₀ (mul_ne_zero nz (nonzero nz ne neg))
  rw [mul_zero,←e,column,eval_finsetSum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  by_cases eq : n%p=i
  · have nn : n≠q := by rintro rfl;exact mid eq
    rw [ite_eq_left eq,ite_eq_left eq,term odd t nz (mem_range.mp hn) nn]
  simp [eq]

#print axioms small
#print axioms term
#print axioms root

end
end Proofs.Beal.VariableOrbitSlopeTrace
