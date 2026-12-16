module

public import Proofs.Beal.VariableOrbitBridgeSpacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Geometric sums at rational frequencies -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeGeometric
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped ComplexConjugate Real
open VariableOrbitBridgeFrequencies
open VariableOrbitBridgeSpacing (height size)
variable {X : ℕ} {S : Finset ℕ} {i j : Index}

def wave (x : ℝ) := Complex.exp (Complex.I * ((2*π*x:ℝ):ℂ))
def z (i : Index) := wave (i.2/i.1)
def gram (N : ℕ) (i j : Index) := ∑ n ∈ range N, (z i*conj (z j))^n

@[simp] theorem unit (i : Index) : ‖z i‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem diff (x y : ℝ) : wave x*conj (wave y) = wave (x-y) := by
  unfold wave
  rw [← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem period (x : ℝ) : wave (x+1) = wave x := by
  unfold wave
  convert Complex.exp_periodic (Complex.I * ((2*π*x:ℝ):ℂ)) using 2
  push_cast
  ring

theorem phase (hi : i ∈ family S) (hj : j ∈ family S) :
    z i * conj (z j) = wave ((gap i j:ℝ)/(i.1*j.1)) := by
  have pi := (mem.mp hi).2.1.trans (mem.mp hi).2.2
  have pj := (mem.mp hj).2.1.trans (mem.mp hj).2.2
  unfold z
  rw [diff]
  rcases relation hi hj with h|h
  · congr 1
    have e : (gap i j:ℝ)+j.2*i.1 = i.2*(j.1:ℝ) := by exact_mod_cast h
    field_simp
    linarith
  rw [← period ((i.2:ℝ)/i.1-j.2/j.1)]
  congr 1
  have e : (gap i j:ℝ)+j.2*i.1 = i.2*(j.1:ℝ)+i.1*j.1 := by exact_mod_cast h
  field_simp
  linarith

theorem chord {x : ℝ} (lo : 0<x) (hi : x≤1/2) : 2*x ≤ ‖wave x - 1‖ := by
  rw [wave,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*x/2=π*x by ring]
  have a := Real.mul_le_sin (by positivity : 0≤π*x)
    (by nlinarith [Real.pi_pos] : π*x≤π/2)
  rw [show 2/π*(π*x) = 2*x by field_simp] at a
  exact le_trans (by linarith) (le_abs_self _)

theorem geom (N : ℕ) {x : ℝ} (lo : 0<x) (hi : x≤1/2) :
    ‖∑ n ∈ range N, wave x^n‖ ≤ x⁻¹ := by
  have h := mul_le_mul_of_nonneg_left (chord lo hi)
      (norm_nonneg (∑ n ∈ range N, wave x^n))
  rw [← norm_mul,geom_sum_mul] at h
  have a := h.trans (norm_sub_le _ _)
  rw [norm_pow,wave,Complex.norm_exp_I_mul_ofReal,one_pow,norm_one] at a
  rw [← one_div,le_div_iff₀ lo]
  unfold wave at *
  linarith

theorem symm (N : ℕ) (i j : Index) : ‖gram N i j‖ = ‖gram N j i‖ := by
  rw [← Complex.norm_conj (gram N i j)]
  simp only [gram,map_sum,map_pow,map_mul,starRingEnd_self_apply,mul_comm]

private theorem half (N : ℕ) (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S)
    (ne : j≠i) (h : gap i j ≤ gap j i) :
    ‖gram N i j‖ ≤ (height X:ℝ)*(gap i j:ℝ)⁻¹ := by
  have pi := (mem.mp hi).2.1.trans (mem.mp hi).2.2
  have pj := (mem.mp hj).2.1.trans (mem.mp hj).2.2
  have g := pos b hi hj ne
  have d : (gap i j:ℝ)/(i.1*j.1)≤1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have := add b hi hj ne
    exact_mod_cast (show gap i j*2 ≤ i.1*j.1 by omega)
  simp only [gram,phase hi hj]
  refine (geom N (by positivity) d).trans ?_
  rw [inv_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size b hi hj) (by positivity)

theorem bound (N : ℕ) (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S)
    (ne : j≠i) : ‖gram N i j‖ ≤ (height X:ℝ)*((gap i j:ℝ)⁻¹+(gap j i:ℝ)⁻¹) := by
  rw [mul_add]
  rcases le_total (gap i j) (gap j i) with h|h
  · exact (half N b hi hj ne h).trans (le_add_of_nonneg_right (by positivity))
  rw [symm]
  exact (half N b hj hi ne.symm h).trans (le_add_of_nonneg_left (by positivity))

#print axioms symm
#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgeGeometric
