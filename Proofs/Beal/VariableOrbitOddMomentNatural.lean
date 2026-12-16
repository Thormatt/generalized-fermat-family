module

public import Proofs.Beal.VariableOrbitOddMomentPeriod
import Mathlib.Tactic

/-! # Small-integer evaluation of the finite moment tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentNatural
open Finset VariableOrbitOddMomentCarry VariableOrbitOddMomentFold
open VariableOrbitOddMomentFloor VariableOrbitOddMomentPeriod
set_option maxHeartbeats 1000000

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def term (q l d n : ℕ) :=
  (l^(n%(q-1)) * if n%q=0 then d*l^(q-2) else (n%q)^(q-2))%q

def cycleSum (q a l d n : ℕ) := total (fun j => term q l d (n+j*a)) q % q

def point (q a l d n : ℕ) :=
  (cycleSum q a l d (label q a n) + q - cycleSum q a l d n)%q

def startAt (q a l d : ℕ) :=
  total (fun i => (i+1)*point q a l d (i+1)) (a-1)%q

def traceAt (q a l d n : ℕ) :=
  total (fun i => point q a l d (i+1)) n%q

def cutAt (q a l d b k : ℕ) :=
  total (fun i => traceAt q a l d (b*(i+1)/k%span q)) (k-1)%q

variable {q : ℕ} [hq : Fact q.Prime] {l : ℕ} (nl : (l:ZMod q)≠0)
local notation "F" => ZMod q

theorem cast_total (f : ℕ → ℕ) (n : ℕ) :
    (total f n : F) = ∑ i ∈ range n, (f i:F) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.cast_add,ih,sum_range_succ]

theorem cast_interval (f : ℕ → ℕ) (n : ℕ) :
    (total (fun i => f (i+1)) (n-1) : F) = ∑ i ∈ Ico 1 n, (f i:F) := by
  rw [cast_total,sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1]

theorem inverse {x : F} (h : x≠0) : x^(q-2)=x⁻¹ := by
  apply mul_right_cancel₀ h
  rw [inv_mul_cancel₀ h,←pow_succ,show q-2+1=q-1 by have := hq.out.one_lt; omega,
    ZMod.pow_card_sub_one_eq_one h]

include nl

theorem cast_term (d n : ℕ) : (term q l d n:F) = -atom (l:F) d n := by
  have u : (l:F)^(n%(q-1))=l^n := by
    conv_rhs => rw [←Nat.mod_add_div n (q-1)]
    rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nl,one_pow,mul_one]
  rw [term,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,u,atom,neg_mul,neg_neg]
  have e : n%q=0 ↔ (n:F)=0 := by rw [←Nat.dvd_iff_mod_eq_zero,ZMod.natCast_eq_zero_iff]
  by_cases h : n%q=0
  · rw [ite_eq_left h,ite_eq_left (e.mp h),Nat.cast_mul,Nat.cast_pow,inverse nl,div_eq_mul_inv]
  · rw [ite_eq_right h,ite_eq_right (e.not.mp h),Nat.cast_pow,ZMod.natCast_mod,inverse (e.not.mp h)]

theorem cast_cycle (a d n : ℕ) :
    (cycleSum q a l d n:F) = -(∑ j ∈ range q, atom (l:F) d (n+j*a)) := by
  rw [cycleSum,ZMod.natCast_mod,cast_total]
  simp only [cast_term nl,sum_neg_distrib]

theorem cast_point {a d : ℕ} (h : (l:F)^a≠1) (n : ℕ) :
    (point q a l d n:F) = row a (l:F) d n * (1-(l:F)^a) := by
  have le : cycleSum q a l d n ≤ cycleSum q a l d (label q a n) + q :=
    le_trans (Nat.mod_lt _ hq.out.pos).le (Nat.le_add_left _ _)
  rw [point,ZMod.natCast_mod,Nat.cast_sub le,Nat.cast_add,ZMod.natCast_self,add_zero,
    cast_cycle nl,cast_cycle nl,neg_sub_neg,row,series,series,averaged,averaged,sub_mul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm),div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]

theorem cast_start {a d : ℕ} (h : (l:F)^a≠1) :
    (startAt q a l d:F) = first (row a (l:F) d) (a-1) * (1-(l:F)^a) := by
  rw [startAt,ZMod.natCast_mod,cast_total,first,pre,sum_Ico_eq_sum_range,Nat.add_sub_cancel,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1,Nat.cast_mul,cast_point nl h,mul_assoc]

theorem cast_trace {a d : ℕ} (h : (l:F)^a≠1) (n : ℕ) :
    (traceAt q a l d n:F) = pre (row a (l:F) d) n * (1-(l:F)^a) := by
  rw [traceAt,ZMod.natCast_mod,cast_total,pre,sum_Ico_eq_sum_range,Nat.add_sub_cancel,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1,cast_point nl h]

theorem cast_cut {a d : ℕ} (h : (l:F)^a≠1) (b k : ℕ) :
    (cutAt q a l d b k:F) = reduced (row a (l:F) d) b k * (1-(l:F)^a) := by
  rw [cutAt,ZMod.natCast_mod,cast_total,reduced,sum_Ico_eq_sum_range,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1,cast_trace nl h]

#print axioms cast_start
#print axioms cast_cut

end Proofs.Beal.VariableOrbitOddMomentNatural
