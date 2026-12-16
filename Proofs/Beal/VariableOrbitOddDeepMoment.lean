module

public import Proofs.Beal.VariableOrbitOddDeepTransform
import Mathlib.Tactic

/-! # Extracting a moment from a multiplicative correlation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepMoment
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

private theorem changeVariable (z f : F → F) (mult : ∀ a b : F, f (a*b)=f a*f b)
    (x : F) (nx : x≠0) :
    (∑ t : F, f t * z (x*t)) = f x⁻¹ * ∑ j : F, f j * z j := by
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ x nx) (fun j => f j * z j),mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [Equiv.mulLeft₀_apply, ←mul_assoc, ←mult, inv_mul_cancel_left₀ nx]

theorem extract {w z : F → F} {b : F} (zero : w 0 = 0)
    (eq : ∀ t : F, (∑ x : F, w x * z (x*t)) = t*b)
    (f : F → F) (mult : ∀ a b : F, f (a*b)=f a*f b)
    (kill : (∑ t : F, f t * t) = 0) :
    (∑ x : F, w x*f x⁻¹) * (∑ j : F, f j * z j) = 0 := by
  calc
    _ = ∑ x : F, w x * ∑ t : F, f t * z (x*t) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx : x=0
      · simp [hx,zero]
      rw [changeVariable z f mult x hx,mul_assoc]
    _ = ∑ t : F, f t * ∑ x : F, w x * z (x*t) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro x _
      ring
    _ = 0 := by
      simp only [eq,←mul_assoc,←sum_mul,kill,zero_mul]

#print axioms extract

end
end Proofs.Beal.VariableOrbitOddDeepMoment
