module

public import Proofs.Beal.VariableOrbitBridgeGram
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # A finite additive large sieve by duality -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeSieve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped ComplexConjugate
open VariableOrbitBridgeFrequencies
open VariableOrbitBridgeGeometric (z)
open VariableOrbitBridgeGram (cost sample dual)
variable {X N : ℕ} {S Q : Finset ℕ}

def coeff (Q : Finset ℕ) (i : Index) := ∑ n ∈ Q, z i^n

theorem pairing (Q : Finset ℕ) (T : Finset Index) :
    ∑ i ∈ T, ‖coeff Q i‖^2 ≤
      ∑ n ∈ Q, ‖sample T (fun i => conj (coeff Q i)) n‖ := by
  let E := ∑ i ∈ T, ‖coeff Q i‖^2
  have h : (E:ℂ) = ∑ n ∈ Q, sample T (fun i => conj (coeff Q i)) n := by
    unfold E
    rw [VariableOrbitBridgeGram.energy]
    unfold sample
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum,mul_comm]
    rfl
  have e : E=‖(E:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold E; positivity)]
  change E ≤ _
  rw [e,h]
  exact norm_sum_le _ _

theorem bound (b : Band X S) (sub : Q ⊆ range N) :
    ∑ i ∈ family S, ‖coeff Q i‖^2 ≤ Q.card*cost X N := by
  let E := ∑ i ∈ family S, ‖coeff Q i‖^2
  let a := fun i => conj (coeff Q i)
  let f := sample (family S) a
  have ep : 0≤E := by unfold E;positivity
  rcases ep.eq_or_lt with eq|pos
  · change E ≤ _
    rw [← eq]
    have g : 0 ≤ Real.log (VariableOrbitBridgeSpacing.height X) := by
      rcases Nat.eq_zero_or_pos (VariableOrbitBridgeSpacing.height X) with h|h
      · simp [h]
      exact Real.log_nonneg (by exact_mod_cast h)
    unfold cost
    positivity
  apply le_of_mul_le_mul_right _ pos
  change E*E ≤ _
  rw [← sq,mul_assoc]
  have h : ∑ n ∈ range N, ‖f n‖^2 ≤ cost X N * E := by
    simpa only [a,Complex.norm_conj] using dual N b a
  calc
    _ ≤ (∑ n ∈ Q, ‖f n‖)^2 := pow_le_pow_left₀ ep (pairing Q (family S)) _
    _ ≤ (Q.card:ℝ) * ∑ n ∈ Q, ‖f n‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _).trans h)
      (Nat.cast_nonneg _)

def width (t : ℕ) := 2*t^104+1

theorem budget {t : ℕ} (big : 2048≤t) : cost (t^64) (width t) ≤ (t:ℝ)^130 := by
  have tt : (2048:ℝ)≤t := by exact_mod_cast big
  have one : (1:ℝ)≤t := by linarith
  have tp : (0:ℝ)<t := by linarith
  have a : (1:ℝ)≤(t:ℝ)^128 := one_le_pow₀ one
  have b : (t:ℝ)^104≤(t:ℝ)^128 := pow_le_pow_right₀ one (by decide)
  have l : Real.log (4*(t:ℝ)^128) ≤ 4+128*(t:ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos tp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have e : 3+4*(2*(1+Real.log (4*(t:ℝ)^128))) ≤ (t:ℝ)^2 := by
    nlinarith
  unfold cost width VariableOrbitBridgeSpacing.height
  push_cast
  rw [show (2*(t:ℝ)^64)^2=4*(t:ℝ)^128 by ring,
    show (t:ℝ)^130=(t:ℝ)^128*(t:ℝ)^2 by ring]
  linarith [mul_le_mul_of_nonneg_left e (by positivity : 0≤(t:ℝ)^128)]

#print axioms bound
#print axioms budget

end
end Proofs.Beal.VariableOrbitBridgeSieve
