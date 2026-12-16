module

public import Proofs.Beal.VariableOrbitSafeIndex
import Mathlib.Tactic

/-! # A twisted convolution detects the two orbits simultaneously -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafePair
open Finset VariableOrbitSafeSimple
noncomputable section
set_option maxHeartbeats 1600000

variable {p q r u : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (ord : orderOf (q:ZMod r)=(r-1)/2) (odd : Odd q)
    (uo : Odd u) (switch : (u:ZMod r)^((r-1)/2)= -1)
    {K : Type*} [Field K] [CharP K q] (χ : (ZMod p)ˣ →* K)
    (π : ZMod q →+* K) (f : (ZMod p)ˣ → ZMod q)
local notation "U" => (ZMod p)ˣ

def corr (u : ℕ) (f : U → ZMod q) (k : U) : ZMod q :=
  ∑ j : U, f j * f (k*(j^u)⁻¹)

omit [CharP K q] in
theorem fourier (u e : ℕ) :
    (∑ i : U, π (corr u f i) * χ i^e) =
      (∑ j : U, π (f j) * χ j^(u*e)) * (∑ j : U, π (f j) * χ j^e) := by
  simp only [corr,map_sum,map_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight (j^u)⁻¹)
  intro i
  change π (f j)*π (f (i*(j^u)⁻¹))*χ i^e =
    π (f j)*χ j^(u*e)*(π (f (i*(j^u)⁻¹))*χ (i*(j^u)⁻¹)^e)
  have a : χ j^(u*e) * χ (i*(j^u)⁻¹)^e = χ i^e := by
    rw [pow_mul,←map_pow,←mul_pow,←map_mul,mul_comm,mul_assoc,inv_mul_cancel,mul_one]
  linear_combination -π (f j) * π (f (i*(j^u)⁻¹)) * a

include safe in
omit hr in
theorem vanish (zero : ∑ i : U, π (f i)*χ i=0)
    {e : ℕ} (rep : ∃ n : ℕ, e ≡ q^n [MOD 2*r]) :
    ∑ i : U, π (f i)*χ i^e=0 := by
  obtain ⟨n,a⟩ := rep
  have h := congrArg (iterateFrobenius K q n) zero
  simp only [map_sum,map_zero,map_mul,iterateFrobenius_def,
    ←map_pow π,ZMod.pow_card_pow] at h
  refine (sum_congr rfl fun i _ => ?_).trans h
  rw [pow_eq_pow_of_modEq a (show χ i ^ (2*r)=1 by rw [←map_pow,period safe,map_one])]

include safe ro ord odd uo switch

theorem paired (zero : ∑ i : U, π (f i)*χ i=0) {k : ℕ}
    (lt : k<r) (ne : 2*k+1 ≠ r) :
    ∑ i : U, π (corr u f i)*χ i^(2*k+1)=0 := by
  rw [fourier]
  rcases VariableOrbitSafeIndex.exponent ro ord odd uo switch lt ne with h|h
  · rw [vanish safe χ π f zero h,mul_zero]
  · rw [vanish safe χ π f zero h,zero_mul]

theorem isolate (zero : ∑ i : U, π (f i)*χ i=0) (j : U) :
    (∑ k ∈ range r, ∑ i : U, π (corr u f i)*χ (i*j⁻¹)^(2*k+1)) =
      (∑ i : U, π (corr u f i)*χ i^r) * χ j⁻¹ ^ r := by
  obtain ⟨b,eb⟩ := ro
  have shift (k : ℕ) :
      (∑ i : U, π (corr u f i)*χ (i*j⁻¹)^(2*k+1)) =
        (∑ i : U, π (corr u f i)*χ i^(2*k+1)) * χ j⁻¹ ^ (2*k+1) := by
    simp only [sum_mul,map_mul,mul_pow,mul_assoc]
  rw [sum_eq_single_of_mem b (mem_range.mpr (by omega : b<r))]
  · rw [shift,←eb]
  · intro k hk ne
    rw [shift,paired safe (show Odd r from ⟨b,eb⟩) ord odd uo switch χ π f zero
      (mem_range.mp hk) (by omega),zero_mul]

#print axioms fourier
#print axioms isolate

end
end Proofs.Beal.VariableOrbitSafePair
