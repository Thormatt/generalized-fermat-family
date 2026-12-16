module

public import Proofs.Beal.VariableOrbitRoomCubicOrient
import Mathlib.Tactic

/-! # The tangent of each oriented point in the common ray coordinates -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicTangent
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicOrient
open VariableOrbitRoomCubicLabels (row)
open VariableOrbitRankProduct (r R invert)
open VariableOrbitRayWildAxis (ray)

private def coeff : Fin 4 → Fin 7 → ℤ :=
  ![![2,2,-2,-4,-2,2,2], ![2,-2,2,-4,2,-2,2],
    ![2,-2,-2,4,-2,-2,2], ![-2,2,2,0,-2,-2,2]]

private def exponent (t : Fin 7) : ℤ := 2*((t.val:ℤ)+1)

private def term (n : ℤ) (t : Fin 7) : ℤ :=
  if n = exponent t then 1 else if n = -exponent t then -1 else 0

private def edge (n : ℤ) := ∃ t, n = exponent t ∨ n = -exponent t
private instance (n : ℤ) : Decidable (edge n) := by unfold edge; infer_instance

private theorem edges : ∀ i e,
    edge (x i e+j i e) ∧ edge (x i e-j i e) ∧
    edge (x i e+k i e) ∧ edge (x i e-k i e) := by
  decide +kernel

private theorem identity : ∀ i e t,
    4 * ((term (x i e+j i e) t + term (x i e-j i e) t) -
         (term (x i e+k i e) t + term (x i e-k i e) t)) =
      coeff (row i).1 t + sign e * coeff (partner i e) t := by
  decide +kernel

variable {F : Type*} [Field F] {w : F}

private def lin (w : F) (f : Fin 7 → ℤ) : F :=
  ∑ t, (f t:F) * ray ((w^2)^(t.val+1))

private theorem read (w : F) (i : Fin 4) :
    lin w (coeff i) = VariableOrbitRoomCubicLabels.L (w^2) i := by
  fin_cases i <;> norm_num [lin,coeff,VariableOrbitRoomCubicLabels.L,Fin.sum_univ_succ] <;> ring

private theorem exponent_eq (w : F) (t : Fin 7) : w^(exponent t) = (w^2)^(t.val+1) := by
  rw [show exponent t = ((2*(t.val+1):ℕ):ℤ) by simp [exponent],zpow_natCast,pow_mul]

private theorem read_term (nw : w ≠ 0) {n : ℤ} (valid : edge n) :
    r (w^n) = lin w (term n) := by
  obtain ⟨t,h|h⟩ := valid
  · have single (u : Fin 7) : term n u = if t=u then 1 else 0 := by
      unfold term
      unfold exponent at *
      split_ifs <;> omega
    unfold lin
    simp_rw [single]
    rw [h,exponent_eq]
    simp [ite_mul,ray,r]
  · have single (u : Fin 7) : term n u = if t=u then -1 else 0 := by
      unfold term
      unfold exponent at *
      split_ifs <;> omega
    unfold lin
    simp_rw [single]
    rw [h,zpow_neg,invert _ (zpow_ne_zero _ nw),exponent_eq]
    simp [ite_mul,ray,r]

/-- The second label of the pair carries the orientation sign. -/
theorem formula (nw : w ≠ 0) (i : Fin 8) (e : Fin 4) :
    4 * V i e w = VariableOrbitRoomCubicLabels.L (w^2) (row i).1 +
      (sign e:F) * VariableOrbitRoomCubicLabels.L (w^2) (partner i e) := by
  obtain ⟨a,b,c,d⟩ := edges i e
  simp only [V,X,J,K,R,←zpow_add₀ nw,←zpow_sub₀ nw,
    read_term nw a,read_term nw b,read_term nw c,read_term nw d,←read,lin,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have id := congrArg (fun z : ℤ => (z:F)) (identity i e t)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat] at id
  linear_combination ray ((w^2)^(t.val+1)) * id

#print axioms formula

end
end Proofs.Beal.VariableOrbitRoomCubicTangent
