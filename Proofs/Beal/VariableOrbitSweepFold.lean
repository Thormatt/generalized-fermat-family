module

public import Proofs.Beal.VariableOrbitSweepDigit
import Mathlib.Tactic

/-! # Sparse verification of the exact integer digit recurrence -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepFold
open Finset VariableFoldedMatrix VariableOrbitSweepDigit
open VariableOrbitSweepSlopeNat (choose choose_eq)
open VariableOrbitSweepSlopeSparse (collect progression)
set_option maxHeartbeats 1100000

def positive (q k : ℕ) : ℕ := if k%2=0 then choose q k else 0
def negative (q k : ℕ) : ℕ := if k%2=0 then 0 else choose q k

def test (p q base code i : ℕ) : Bool :=
  let j := (p-q%p+i)%p
  q*digit p base code i + collect p q i (negative q) + (if i=0 then 1 else 0) ==
    q*digit p base code j + collect p q i (positive q) + (if i=q%p then 1 else 0)

def valid (p q base code : ℕ) : Bool := all (test p q base code) p

noncomputable section
variable {p q base code : ℕ} [hp : Fact p.Prime]

theorem signs {k : ℕ} (lt : k≤q) :
    (positive q k : ℤ) - negative q k = (-1:ℤ)^k * q.choose k := by
  unfold positive negative
  rw [choose_eq lt]
  rcases Nat.even_or_odd k with e | o
  · simp only [Nat.even_iff.mp e,↓reduceIte,Nat.cast_zero,sub_zero,e.neg_one_pow,one_mul]
  simp only [Nat.odd_iff.mp o,show ¬(1:ℕ)=0 by decide,↓reduceIte,Nat.cast_zero,zero_sub,
    o.neg_one_pow,neg_one_mul]

theorem terms (j : Fin p) :
    (collect p q j.val (positive q) : ℤ) - collect p q j.val (negative q) =
    folded q j := by
  rw [progression j.isLt,progression j.isLt,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have e : j = Fin.ofNat p k ↔ k%p=j.val := by rw [←Fin.val_inj,Fin.val_ofNat,eq_comm]
  by_cases eq : k%p=j.val
  · rw [ite_eq_left eq,ite_eq_left eq,ite_eq_left (e.mpr eq),signs (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right (mt e.mp eq),sub_self]

theorem sound (ok : valid p q base code) : Equation p q base code := by
  intro j
  have z := each (f:=test p q base code) ok j.isLt
  simp only [test,beq_iff_eq] at z
  have zi := congrArg (Nat.cast : ℕ → ℤ) z
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at zi
  rw [←terms,Fin.val_sub,Fin.val_ofNat]
  simp only [←Fin.val_inj,Fin.val_zero,Fin.val_ofNat]
  linear_combination zi

#print axioms terms
#print axioms sound

end
end Proofs.Beal.VariableOrbitSweepFold
