module

public import Proofs.Beal.VariableOrbitPairEnergy
import Mathlib.Tactic

/-! # Bounding the discrepancy of a subgroup by the product count variance -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairCoset
noncomputable section

open Finset
open scoped Classical
open VariableOrbitPairEnergy (prod ratio center)
variable {G : Type*} [CommGroup G] [Fintype G]
set_option maxHeartbeats 1000000

def mass (f : G → ℝ) (H : Subgroup G) (x : G) : ℝ :=
  ∑ h ∈ (H : Set G).toFinset, f (h*x)

theorem translate (f : G → ℝ) (H : Subgroup G) (x : G) {h : G} (mem : h ∈ H) :
    mass f H (h*x) = mass f H x := by
  refine sum_bij' (fun k _ => k*h) (fun k _ => k/h) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hk => Set.mem_toFinset.mpr (H.mul_mem (Set.mem_toFinset.mp hk) mem)
  · exact fun _ hk => Set.mem_toFinset.mpr (H.div_mem (Set.mem_toFinset.mp hk) mem)
  · exact fun _ _ => mul_div_cancel_right _ _
  · exact fun _ _ => div_mul_cancel _ _
  · exact fun k _ => congrArg f (mul_assoc k h x).symm

/-- Each coset contributes one square, repeated at every element of the coset. -/
theorem identity (f : G → ℝ) (H : Subgroup G) :
    (∑ x, mass f H x ^ 2) =
      ((H : Set G).toFinset.card : ℝ) * ∑ h ∈ (H : Set G).toFinset, ratio f h := by
  let S := (H : Set G).toFinset
  have rhs : (∑ h ∈ S, ratio f h) = ∑ x, f x * mass f H x := by
    unfold ratio
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  have row (h : G) (mem : h ∈ S) :
      (∑ x, f (h*x) * mass f H x) = ∑ x, f x * mass f H x := by
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro x
    change _ = f (h*x) * mass f H (h*x)
    rw [translate f H x (Set.mem_toFinset.mp mem)]
  calc
    _ = ∑ x, ∑ h ∈ S, f (h*x) * mass f H x := by
      exact sum_congr rfl fun _ _ => by rw [sq,←sum_mul]; rfl
    _ = ∑ _h ∈ S, ∑ x, f x * mass f H x := by
      rw [sum_comm]
      exact sum_congr rfl row
    _ = _ := by rw [sum_const,nsmul_eq_mul,←rhs]

theorem lower (f : G → ℝ) (H : Subgroup G) :
    (∑ x ∈ (H : Set G).toFinset, f x)^2 ≤ ∑ h ∈ (H : Set G).toFinset, ratio f h := by
  let S := (H : Set G).toFinset
  have pos : 0 < S.card := card_pos.mpr ⟨1,Set.mem_toFinset.mpr H.one_mem⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (S.card:ℝ))
  calc
    _ = ∑ _x ∈ S, (∑ x ∈ S, f x)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ x ∈ S, mass f H x ^ 2 := by
      apply sum_congr rfl
      intro h mem
      have e := translate f H 1 (Set.mem_toFinset.mp mem)
      rw [mul_one] at e
      rw [e]
      simp only [mass,mul_one,S]
    _ ≤ ∑ x, mass f H x ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sq_nonneg _)
    _ = _ := identity f H

theorem bound (f : G → ℝ) (H : Subgroup G) (m : ℝ) :
    ((∑ x ∈ (H : Set G).toFinset, f x) - (H : Set G).toFinset.card *
      ((∑ x, f x) / (Fintype.card G:ℝ)))^4 ≤
      (Fintype.card G:ℝ) * ∑ x, (prod f x - m)^2 := by
  let S := (H : Set G).toFinset
  have e : (∑ x ∈ S, center f x) =
      (∑ x ∈ S, f x) - S.card * ((∑ x, f x) / (Fintype.card G:ℝ)) := by
    rw [show (∑ x ∈ S, center f x) = ∑ x ∈ S, (f x -
      (∑ y, f y) / (Fintype.card G:ℝ)) from rfl,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [←e,show 4=2*2 by rfl,pow_mul]
  calc
    _ ≤ (∑ x ∈ S, ratio (center f) x)^2 := pow_le_pow_left₀ (sq_nonneg _)
      (lower (center f) H) _
    _ ≤ (S.card:ℝ) * ∑ x ∈ S, ratio (center f) x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      refine mul_le_mul (Nat.cast_le.mpr (card_le_univ S)) ?_
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun _ _ _ => sq_nonneg _)).trans (VariableOrbitPairEnergy.centered_le f m)

#print axioms identity
#print axioms lower
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairCoset
