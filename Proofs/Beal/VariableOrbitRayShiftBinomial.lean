module

public import Proofs.Beal.VariableOrbitRayShiftFourier
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # Binomial expansion of the two Witt logarithmic digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftBinomial
open Finset VariableWitt VariableOrbitRayShiftDigit
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500

def entry (q i : ℕ) := q.choose i / q

variable {q : ℕ} [hq : Fact q.Prime]

theorem entry_spec {i : ℕ} (hi : i ∈ Ico 1 q) : q * entry q i = q.choose i := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hi
  exact Nat.mul_div_cancel' (hq.out.dvd_choose_self (by omega) lt)

theorem entry_nonzero {i : ℕ} (hi : i ∈ Ico 1 q) : ¬ q ∣ entry q i := by
  have h := Nat.choose_mul_factorial_mul_factorial (mem_Ico.mp hi).2.le
  have z : q.factorial = q*(q-1).factorial := by
    nth_rw 1 [←Nat.sub_add_cancel hq.out.one_le]
    rw [Nat.factorial_succ,Nat.sub_add_cancel hq.out.one_le]
  rw [←entry_spec hi,z,mul_assoc,mul_assoc] at h
  have e := Nat.mul_left_cancel hq.out.pos h
  intro bad
  have d : q ∣ (q-1).factorial := e ▸ dvd_mul_of_dvd_left bad _
  have := hq.out.dvd_factorial.mp d
  have := hq.out.pos
  omega

def P (q : ℕ) {R : Type*} [CommRing R] (x : R) :=
  ∑ i ∈ Ico 1 q, (entry q i:R)*x^i

theorem expansion {R : Type*} [CommRing R] (x : R) :
    (1+x)^q=1+x^q+q*P q x := by
  rw [add_comm 1,add_pow,sum_range_succ,
    ←sum_range_add_sum_Ico _ hq.out.one_le,sum_range_one]
  simp only [pow_zero,one_pow,mul_one,Nat.choose_zero_right,Nat.choose_self,
    Nat.cast_one]
  rw [add_right_comm 1 _ (x^q),P,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [←mul_assoc,←Nat.cast_mul,entry_spec hi,mul_comm]

noncomputable section
variable {K : Type*} [Field K] [Finite K] [CharP K q]
local notation "π" => ρ q K
local notation "Z" => liftRoot q
local notation "σ" => WittVector.map (frobenius K q)

theorem digit {x : W q K} (hx : σ x=x^q) :
    π (delta (1+x)) = -P q (π x) := by
  have e := spec (1+x)
  rw [map_add,map_one,hx,expansion] at e
  have eq : delta (1+x) = -P q x := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:W q K)≠0)
    linear_combination -e
  rw [eq,map_neg]
  simp only [P,map_sum,map_mul,map_pow,map_natCast]

theorem positive (w : K) : D (1+Z w) = -P q w/(1+w)^q := by
  rw [D,digit,map_add,map_one,residue_liftRoot]
  rw [liftRoot,WittVector.map_teichmuller,frobenius_def]
  exact liftRoot_pow q w q

theorem negative (odd : Odd q) (w : K) : D (1-Z w) = -P q (-w)/(1-w)^q := by
  rw [sub_eq_add_neg,D,digit,map_add,map_one,map_neg,residue_liftRoot,sub_eq_add_neg]
  rw [map_neg,odd.neg_pow,liftRoot,WittVector.map_teichmuller,frobenius_def]
  exact congrArg Neg.neg (liftRoot_pow q w q)

theorem neg_one (odd : Odd q) : P q (-1:K)=0 := by
  have e := digit (K:=K) (q:=q) (x:=-1) (by rw [map_neg,map_one,odd.neg_pow,one_pow])
  have eq := spec (0:W q K)
  rw [map_zero,zero_pow hq.out.ne_zero,sub_zero,eq_comm] at eq
  rw [add_neg_cancel,(mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr hq.out.ne_zero),
    map_zero,map_neg,map_one,eq_comm,neg_eq_zero] at e
  exact e

#print axioms entry_nonzero
#print axioms positive
#print axioms negative
#print axioms neg_one
end
end Proofs.Beal.VariableOrbitRayShiftBinomial
