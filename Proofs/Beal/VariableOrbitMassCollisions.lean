module

public import Proofs.Beal.VariableOrbitMassSquares
import Mathlib.Tactic

/-! # Two distinct prime divisors with a large common divisor of their shifts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassCollisions
noncomputable section

open Finset
open scoped Classical
open VariableOrbitMassSquares (multiples unite tail)
set_option maxHeartbeats 1200000

variable {X N m : ℕ}

private def bag (X m : ℕ) : Finset ℕ :=
  (Icc 1 X).biUnion fun j => (Icc 1 X).biUnion fun k =>
    {n ∈ Icc 1 X | (m*j+1)*(m*k+1) ∣ n}

private theorem weight (X : ℕ) (hm : 0<m) :
    ((bag X m).card:ℝ) ≤ (X:ℝ)*(1+Real.log X)^2*((m:ℝ)^2)⁻¹ := by
  let H := ∑ j ∈ Icc 1 X, (j:ℝ)⁻¹
  have hp : 0 ≤ H := by unfold H; positivity
  have hi : H ≤ 1 + Real.log X := by
    simpa only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log X
  calc
    _ ≤ ∑ j ∈ Icc 1 X, (X:ℝ)*((m:ℝ)^2)⁻¹*(j:ℝ)⁻¹*H := by
      unfold bag
      apply unite
      intro j hj
      have pj : 0 < j := (mem_Icc.mp hj).1
      unfold H
      rw [mul_sum]
      apply unite
      intro k hk
      have pk : 0 < k := (mem_Icc.mp hk).1
      have le : m^2*j*k ≤ (m*j+1)*(m*k+1) := calc
        _ = (m*j)*(m*k) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
      calc
        _ ≤ (X:ℝ)/(((m*j+1)*(m*k+1):ℕ):ℝ) := multiples X (by positivity)
        _ ≤ (X:ℝ)/((m^2*j*k:ℕ):ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr le)
        _ = _ := by
          simp only [Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv,mul_inv]
          ring
    _ = (X:ℝ)*H^2*((m:ℝ)^2)⁻¹ := by
      rw [←sum_mul,←mul_sum]
      unfold H
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hi _) (by positivity)) (by positivity)

private theorem index {r : ℕ} (hr : r.Prime) (le : r ≤ X) (dv : m ∣ r-1) :
    m ≤ X ∧ ∃ j ∈ Icc 1 X, m*j+1=r := by
  have pos : 0 < r-1 := Nat.sub_pos_of_lt hr.one_lt
  have up := (Nat.sub_le r 1).trans le
  refine ⟨(Nat.le_of_dvd pos dv).trans up,?_⟩
  obtain ⟨j,e⟩ := dv
  have h : j ∣ r-1 := ⟨m,e.trans (Nat.mul_comm _ _)⟩
  exact ⟨j,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h pos,(Nat.le_of_dvd pos h).trans up⟩,
    by rw [←e,Nat.sub_add_cancel hr.one_lt.le]⟩

theorem bound (pos : 0<X) (low : 0<N) :
    (#{n ∈ Icc 1 X | ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
       N < Nat.gcd (r-1) (s-1)} : ℝ) ≤ (X:ℝ)*(1+Real.log X)^2/N := by
  have sub : {n ∈ Icc 1 X | ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
       N < Nat.gcd (r-1) (s-1)} ⊆ (Ioc N X).biUnion (bag X) := by
    intro n hn
    obtain ⟨i,r,hr,s,hs,ne,high⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp i
    have pr := Nat.prime_of_mem_primeFactors hr
    have ps := Nat.prime_of_mem_primeFactors hs
    have dr := Nat.dvd_of_mem_primeFactors hr
    have ds := Nat.dvd_of_mem_primeFactors hs
    obtain ⟨le,j,hj,ej⟩ := index pr ((Nat.le_of_dvd lo dr).trans hi)
      (Nat.gcd_dvd_left (r-1) (s-1))
    obtain ⟨_,k,hk,ek⟩ := index ps ((Nat.le_of_dvd lo ds).trans hi)
      (Nat.gcd_dvd_right (r-1) (s-1))
    refine mem_biUnion.mpr ⟨_,mem_Ioc.mpr ⟨high,le⟩,
      mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨i,?_⟩⟩⟩⟩
    rw [ej,ek]
    exact ((Nat.coprime_primes pr ps).mpr ne).mul_dvd_of_dvd_of_dvd dr ds
  calc
    _ ≤ (((Ioc N X).biUnion (bag X)).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ ∑ m ∈ Ioc N X, (X:ℝ)*(1+Real.log X)^2*((m:ℝ)^2)⁻¹ :=
      unite _ _ fun _ hm => weight X (low.trans (mem_Ioc.mp hm).1)
    _ ≤ _ := by
      rw [←mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (tail X low)
        (mul_nonneg (by exact_mod_cast pos.le) (sq_nonneg _))

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassCollisions
