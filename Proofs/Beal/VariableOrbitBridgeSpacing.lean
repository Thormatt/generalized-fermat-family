module

public import Proofs.Beal.VariableOrbitBridgeFrequencies
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # A harmonic bound for the sum of reciprocal cyclic differences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeSpacing
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBridgeFrequencies
variable {X : ℕ} {S : Finset ℕ} {i j : Index}

theorem harmonic_sum {T : Finset Index} {f : Index → ℕ} {Y : ℕ}
    (inj : Set.InjOn f ↑T) (bd : ∀ j ∈ T, 0<f j ∧ f j≤Y) :
    ∑ j ∈ T, ((f j:ℝ))⁻¹ ≤ 1 + Real.log Y := by
  have sub : T.image f ⊆ Icc 1 Y := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (bd j hj)
  calc
    _ = ∑ a ∈ T.image f, (a:ℝ)⁻¹ := (sum_image inj).symm
    _ ≤ ∑ a ∈ Icc 1 Y, (a:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log Y := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log Y

def height (X : ℕ) := (2*X)^2

theorem size (b : Band X S) (hi : i ∈ family S) (hj : j ∈ family S) :
    i.1*j.1 ≤ height X :=
  (Nat.mul_le_mul (b.high _ (mem.mp hi).1) (b.high _ (mem.mp hj).1)).trans_eq (sq _).symm

theorem estimate (b : Band X S) (hi : i ∈ family S) :
    ∑ j ∈ (family S).erase i, ((gap i j:ℝ)⁻¹ + (gap j i:ℝ)⁻¹) ≤
      2*(1+Real.log (height X)) := by
  have lower (j : Index) (hj : j ∈ (family S).erase i) :
      0<gap i j ∧ 0<gap j i ∧ gap i j + gap j i ≤ height X := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact ⟨pos b hi hj ne,pos b hj hi ne.symm,(add b hi hj ne).le.trans (size b hi hj)⟩
  rw [sum_add_distrib,two_mul]
  exact add_le_add (harmonic_sum ((inj b hi).mono (by exact_mod_cast erase_subset i (family S)))
    (fun j hj => by have := lower j hj;omega))
    (harmonic_sum (rev_inj b hi) (fun j hj => by have := lower j hj;omega))

#print axioms estimate

end
end Proofs.Beal.VariableOrbitBridgeSpacing
