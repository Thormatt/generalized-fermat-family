module

public import Proofs.Beal.VariableOrbitSafeIntervals
import Mathlib.Tactic

/-! # Quadratic moments from partial sums at rational cutoffs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionTwist
open Finset VariableOrbitSafeIntervals VariableOrbitProgressionConvolution
open VariableOrbitSafeParity (eps signed signed_sum)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6700

variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q < p) (cls : (p:ZMod q)= -1) (odd : Odd q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ

def moment (p q : ℕ) [Fact p.Prime] (e : ℕ) : ZMod q :=
  ∑ k ∈ Ico 1 q, (k:ZMod q)^e * window q p k

include odd in
theorem gt : 2 < q := by obtain ⟨i,h⟩ := odd; have := hq.out.two_le; omega

theorem initial (i : U) (e : ℕ) :
    (∑ k ∈ Ico 1 ((i:P).val%q+1), (k:Q)^e) * eps q r i =
    ∑ k ∈ Ico 1 q, (k:Q)^e * (if k ≤ (i:P).val%q then eps q r i else 0) := by
  have le : Ico 1 ((i:P).val%q+1) ⊆ Ico 1 q := fun k h =>
    mem_Ico.mpr ⟨(mem_Ico.mp h).1,lt_of_lt_of_le (mem_Ico.mp h).2
      (Nat.mod_lt (i:P).val hq.out.pos)⟩
  rw [sum_mul,←sum_subset le (f:=fun (k : ℕ) => (k:Q)^e *
    (if k ≤ (i:P).val%q then eps q r i else 0)) (by
      intro k hk hn
      rw [ite_eq_right (fun h => hn (mem_Ico.mpr ⟨(mem_Ico.mp hk).1,
        Nat.lt_succ_iff.mpr h⟩)),mul_zero])]
  refine sum_congr rfl fun k h => ?_
  rw [ite_eq_left (Nat.le_of_lt_succ (mem_Ico.mp h).2)]

include safe ro large cls odd

theorem total : ∑ i : U, eps q r i = 0 := by
  have e := reduction safe ro large (gt odd) cls q
  have f := reflected safe ro large (gt odd) cls q
  have lt (j : ℕ) : j%q < q := Nat.mod_lt _ hq.out.pos
  simp only [lt,ite_true] at e f
  apply (mul_eq_zero.mp (show (2:Q)*(∑ i : U, eps q r i)=0 from ?_)).resolve_left (two_ne odd)
  rw [two_mul,add_eq_zero_iff_eq_neg]
  exact f.trans (congrArg Neg.neg e.symm)

theorem upper (k : ℕ) :
    (∑ i : U, if k ≤ (i:P).val%q then eps q r i else 0) = -(window q p k:Q) := by
  rw [eq_neg_iff_add_eq_zero,←reduction safe ro large (gt odd) cls k,
    ←sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (total safe ro large cls odd)
  by_cases h : k ≤ (i:P).val%q
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add]

/-- For exponent e, the row of partial power sums pairs against the
negative e-th moment of the interval sums. -/
theorem sums (e : ℕ) :
    (∑ i : U, (∑ k ∈ Ico 1 ((i:P).val%q+1), (k:Q)^e) * eps q r i) =
    -moment p q e := by
  simp_rw [initial]
  rw [sum_comm]
  simp only [←mul_sum,upper safe ro large cls odd,mul_neg,sum_neg_distrib,moment]

theorem base : signed r (A p q) = -2 * moment p q 0 := by
  have count (i : U) : (∑ _k ∈ Ico 1 ((i:P).val%q+1), (1:Q)) = (i:P).val := by
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel,nsmul_eq_mul,mul_one,ZMod.natCast_mod]
  have e := sums safe ro large cls odd 0
  simp only [pow_zero,count] at e
  rw [signed_sum]
  simp only [A,coeff_pack,add_mul,mul_assoc,one_mul,sum_add_distrib,←mul_sum,
    total safe ro large cls odd,e]
  ring

theorem mixed (t : ℕ) : signed r (B p q t) = -2 * moment p q (q-1-t) := by
  rw [signed_sum]
  simp only [B,coeff_pack,mul_assoc,←mul_sum,sums safe ro large cls odd]
  ring

#print axioms total
#print axioms sums
#print axioms base
#print axioms mixed
end
end Proofs.Beal.VariableOrbitProgressionTwist
