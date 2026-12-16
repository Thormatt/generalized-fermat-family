module

public import Proofs.Beal.VariableOrbitSafeSimple
import Mathlib.Tactic

/-! # Fourier inversion using only odd exponents -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeFourier
open Finset VariableOrbitSafeSimple
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=r-1) (odd : Odd q)
    {K : Type*} [Field K] (χ : (ZMod p)ˣ →* K)
local notation "U" => (ZMod p)ˣ

theorem sign_sq : χ (-1)^2 = 1 := by rw [←map_pow,neg_one_sq,map_one]

include safe

omit hr in
theorem period_sq (x : U) : (χ x ^ 2)^r=1 := by
  rw [←pow_mul,←map_pow,period safe,map_one]

theorem kernel_sum (big : ∃ i : U, χ i ^ 2 ≠ 1) (x : U) :
    ∑ k ∈ range r, χ x ^ (2*k+1) =
      (if x=1 then (r:K) else 0) + (if x= -1 then (r:K)*χ (-1) else 0) := by
  simp_rw [pow_succ,pow_mul,←sum_mul]
  have ne : (1:U) ≠ -1 := by
    intro e
    have a := congrArg (fun j : U => (j:ZMod p)) e
    simp only [Units.val_one,Units.val_neg] at a
    have z : (2:ZMod p)=0 := by linear_combination a
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at z
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hr.out.one_lt;omega) z
  by_cases e : χ x ^ 2 = 1
  · rw [e]
    rcases kernel safe χ big x e with f | f
    · simp [f,ne]
    · simp [f,Ne.symm ne]
  · have a := geom_sum_mul (χ x ^ 2) r
    rw [period_sq safe χ,sub_self] at a
    have n : x≠1 := by rintro rfl; simp at e
    have m : x≠ -1 := by rintro rfl; exact e (sign_sq χ)
    rw [(mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr e),zero_mul,
      ite_eq_right n,ite_eq_right m,add_zero]

variable [CharP K q] (π : ZMod q →+* K) (f : (ZMod p)ˣ → ZMod q)

omit [CharP K q] in
theorem invert (big : ∃ i : U, χ i ^ 2 ≠ 1)
    (parity : ∀ i : U, π (f (-i)) = χ (-1) * π (f i)) (j : U) :
    (∑ k ∈ range r, ∑ i : U, π (f i)*χ (i*j⁻¹)^(2*k+1)) = (2*(r:K))*π (f j) := by
  rw [sum_comm]
  simp_rw [←mul_sum,kernel_sum safe χ big]
  have one (i : U) : i*j⁻¹=1 ↔ i=j := by rw [mul_inv_eq_one]
  have minus (i : U) : i*j⁻¹= -1 ↔ i= -j := by rw [mul_inv_eq_iff_eq_mul,neg_one_mul]
  simp only [one,minus,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [parity]
  linear_combination (r:K)*π (f j)*sign_sq χ

include ro ord odd

theorem isolate (zero : ∑ i : U, π (f i)*χ i=0) (j : U) :
    (∑ k ∈ range r, ∑ i : U, π (f i)*χ (i*j⁻¹)^(2*k+1)) =
      (∑ i : U, π (f i)*χ i^r) * χ j⁻¹ ^ r := by
  obtain ⟨b,eb⟩ := ro
  have shift (k : ℕ) :
      (∑ i : U, π (f i)*χ (i*j⁻¹)^(2*k+1)) =
        (∑ i : U, π (f i)*χ i^(2*k+1)) * χ j⁻¹ ^ (2*k+1) := by
    simp only [sum_mul,map_mul,mul_pow,mul_assoc]
  rw [sum_eq_single_of_mem b (mem_range.mpr (by omega : b<r))]
  · rw [shift,←eb]
  · intro k hk ne
    rw [shift,vanish safe (show Odd r from ⟨b,eb⟩) ord odd χ π f zero (mem_range.mp hk)
      (by omega),zero_mul]

theorem constant_squares (zero : ∑ i : U, π (f i)*χ i=0)
    (parity : ∀ i : U, π (f (-i)) = χ (-1) * π (f i))
    (big : ∃ i : U, χ i ^ 2 ≠ 1) (i j : U) : f i ^ 2 = f j ^ 2 := by
  have a (x : U) : (2*(r:K))^2 * (π (f x))^2 = (∑ i : U, π (f i)*χ i^r)^2 := by
    rw [←mul_pow,←invert safe χ π f big parity x,isolate safe ro ord odd χ π f zero,
      mul_pow,pow_right_comm (χ x⁻¹),period_sq safe χ,mul_one]
  have nr : (r:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K q,Nat.prime_dvd_prime_iff_eq hq.out hr.out]
    intro eq
    subst q
    rw [ZMod.natCast_self,orderOf_zero] at ord
    have := hr.out.one_lt
    omega
  have nt : (2:K)≠0 := by
    have h : 2<q := by obtain ⟨n,e⟩ := odd;have := hq.out.two_le;omega
    rw [←Nat.cast_two,Ne,CharP.cast_eq_zero_iff K q]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h
  apply π.injective
  rw [map_pow,map_pow]
  exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero nt nr)) ((a i).trans (a j).symm)

#print axioms constant_squares

end
end Proofs.Beal.VariableOrbitSafeFourier
