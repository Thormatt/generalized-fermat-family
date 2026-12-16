module

public import Proofs.Beal.VariableOrbitGeneralIntervals
public import Proofs.Beal.VariableOrbitUniversalAlgebra
public import Proofs.Beal.VariableOrbitProgressionTwist
import Mathlib.Tactic

/-! # All quadratic Jacobi sums up to invertible factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralTwist
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitGeneralIntervals
open VariableOrbitSafeIntervals (window)
open VariableOrbitProgressionConvolution (coeff_pack two_ne)
open VariableOrbitUniversalAlgebra (A B)
open VariableOrbitProgressionTwist (moment)
open VariableOrbitSafeParity (eps signed signed_sum)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem initial (i : U) (e : ℕ) :
    (∑ k ∈ Ico 1 (index q i+1), (k:Q)^e) * eps q r i =
    ∑ k ∈ Ico 1 q, (k:Q)^e * (if k ≤ index q i then eps q r i else 0) := by
  have le : Ico 1 (index q i+1) ⊆ Ico 1 q := fun k h =>
    mem_Ico.mpr ⟨(mem_Ico.mp h).1,lt_of_lt_of_le (mem_Ico.mp h).2
      (bound i)⟩
  rw [sum_mul,←sum_subset le (f:=fun (k : ℕ) => (k:Q)^e *
    (if k ≤ index q i then eps q r i else 0)) (by
      intro k hk hn
      rw [ite_eq_right (fun h => hn (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,
        Nat.lt_succ_iff.mpr h⟩)),mul_zero])]
  refine sum_congr rfl fun k h => ?_
  rw [ite_eq_left (Nat.le_of_lt_succ (mem_Ico.mp h).2)]

include ne safe ro odd

theorem total : ∑ i : U, eps q r i = 0 := by
  have e := reduction ne safe q
  have f := reflected ne safe ro q
  simp only [bound,ite_true] at e f
  apply (mul_eq_zero.mp (show (2:Q)*(∑ i : U, eps q r i)=0 from ?_)).resolve_left (two_ne odd)
  rw [two_mul,add_eq_zero_iff_eq_neg]
  exact f.trans (congrArg Neg.neg e.symm)

theorem upper (k : ℕ) :
    (∑ i : U, if k ≤ index q i then eps q r i else 0) = -(sign r ne*(window q p k:Q)) := by
  rw [eq_neg_iff_add_eq_zero,←reduction ne safe k,
    ←sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (total ne safe ro odd)
  by_cases h : k ≤ index q i
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add]

/-- For exponent e, the row of partial power sums pairs against the
negative e-th moment of the interval sums. -/
theorem sums (e : ℕ) :
    (∑ i : U, (∑ k ∈ Ico 1 (index q i+1), (k:Q)^e) * eps q r i) =
    -(sign r ne * moment p q e) := by
  simp_rw [initial]
  rw [sum_comm]
  simp only [←mul_sum,upper ne safe ro odd,mul_neg,sum_neg_distrib,moment,mul_left_comm _ (sign r ne),←mul_sum]

theorem base : signed r (A p q) = (2:Q)*p*sign r ne*moment p q 0 := by
  have count (i : U) : (∑ _k ∈ Ico 1 (index q i+1), (1:Q)) = (index q i:Q) := by
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  have e := sums ne safe ro odd 0
  simp only [pow_zero,count] at e
  have a (i : U) : (A p q).coeff i = (-2:Q)*p*(index q i:Q)-p := by
    rw [A,coeff_pack,index,ZMod.natCast_zmod_val,mul_assoc,
      VariableOrbitUniversalCut.recover ne]
    ring
  rw [signed_sum]
  simp only [a,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,total ne safe ro odd,e]
  ring

theorem mixed (t : ℕ) :
    signed r (B p q t) = -(2*(-(p:Q))^(q-1-t)*sign r ne)*moment p q (q-1-t) := by
  rw [signed_sum]
  have s := sums ne safe ro odd (q-1-t)
  unfold index at s
  simp only [B,coeff_pack,VariableOrbitUniversalRows.partialSum,mul_assoc,←mul_sum,s]
  ring

#print axioms total
#print axioms sums
#print axioms base
#print axioms mixed

end
end Proofs.Beal.VariableOrbitGeneralTwist
