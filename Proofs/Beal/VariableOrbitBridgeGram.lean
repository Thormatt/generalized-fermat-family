module

public import Proofs.Beal.VariableOrbitBridgeGeometric
import Mathlib.Tactic

/-! # Absolute Gram row sums and the dual large sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeGram
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped ComplexConjugate
open VariableOrbitBridgeFrequencies
open VariableOrbitBridgeSpacing (height estimate)
open VariableOrbitBridgeGeometric (gram z)
variable {X N : ℕ} {S : Finset ℕ} {i j : Index}

def cost (X N : ℕ) : ℝ := N + height X * (2*(1+Real.log (height X)))

theorem row (N : ℕ) (b : Band X S) (hi : i ∈ family S) :
    ∑ j ∈ family S, ‖gram N i j‖ ≤ cost X N := by
  have diag : ‖gram N i i‖ ≤ N := by
    unfold gram
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, VariableOrbitBridgeGeometric.unit]
  rw [← add_sum_erase _ _ hi]
  apply add_le_add diag
  calc
    _ ≤ ∑ j ∈ (family S).erase i, (height X:ℝ)*((gap i j:ℝ)⁻¹+(gap j i:ℝ)⁻¹) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨ne,h⟩ := mem_erase.mp hj
      exact VariableOrbitBridgeGeometric.bound N b hi h ne
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (estimate b hi) (by positivity)

theorem energy {α : Type} (T : Finset α) (f : α → ℂ) :
    ((∑ i ∈ T, ‖f i‖^2:ℝ):ℂ) = ∑ i ∈ T, f i * conj (f i) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']

def sample (T : Finset Index) (a : Index → ℂ) (n : ℕ) :=
  ∑ i ∈ T, a i*z i^n

theorem expand (N : ℕ) (T : Finset Index) (a : Index → ℂ) :
    ((∑ n ∈ range N, ‖sample T a n‖^2:ℝ):ℂ) =
      ∑ i ∈ T, ∑ j ∈ T, a i*conj (a j)*gram N i j := by
  rw [energy]
  simp only [sample,map_sum,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [gram,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [map_mul,map_pow,mul_pow]
  ring

theorem dual (N : ℕ) (b : Band X S) (a : Index → ℂ) :
    ∑ n ∈ range N, ‖sample (family S) a n‖^2 ≤
      cost X N * ∑ i ∈ family S, ‖a i‖^2 := by
  let T := family S
  let F := fun i j => ‖gram N i j‖ * ‖a i‖^2
  have bd : ∑ i ∈ T, ∑ j ∈ T, F i j ≤ cost X N * ∑ i ∈ T, ‖a i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold F
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row N b hi) (sq_nonneg _)
  let E := ∑ n ∈ range N, ‖sample T a n‖^2
  have en : E=‖(E:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold E; positivity)]
  have bd' : E ≤ ∑ i ∈ T, ∑ j ∈ T, (F i j + F j i)/2 := by
    rw [en,show (E:ℂ)=_ from expand N T a]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
    refine sum_le_sum fun j hj => ?_
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_conj,VariableOrbitBridgeGeometric.symm N j i]
    have h := mul_nonneg (norm_nonneg (gram N i j)) (sq_nonneg (‖a i‖-‖a j‖))
    linarith
  simp only [← sum_div,sum_add_distrib] at bd'
  rw [show (∑ i ∈ T, ∑ j ∈ T, F j i)=∑ i ∈ T, ∑ j ∈ T, F i j from sum_comm] at bd'
  change E ≤ cost X N * ∑ i ∈ T, ‖a i‖^2
  linarith

#print axioms row
#print axioms dual

end
end Proofs.Beal.VariableOrbitBridgeGram
