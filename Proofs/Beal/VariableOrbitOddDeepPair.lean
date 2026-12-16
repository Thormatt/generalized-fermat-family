module

public import Proofs.Beal.VariableOrbitOddDeepSquare
public import Proofs.Beal.VariableOrbitOddDeepMoment
import Mathlib.Tactic

/-! # Pair the second and inverse-cubic moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepPair
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepMoment VariableOrbitOddDeepSquare
open VariableOrbitOddDeepTransform VariableOrbitOddDeepHarmonic
variable {l b : ZMod q}

theorem cubic (hl : 3<q) (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*b) :
    T₃ l = 0 := by
  have h := extract (by simp [W]) eq (fun x => x^2) (fun a b => mul_pow a b 2)
    (by simp_rw [←pow_succ]; exact power hl 3 (by decide))
  have e := (mul_eq_zero.mp h).resolve_right (left hl nl ne nm)
  rw [←e]
  apply sum_congr rfl
  intro x _
  rw [W]
  ring

private theorem cube_inv (x : F) : (x⁻¹)^3*x=(x⁻¹)^2 := by
  by_cases h : x=0
  · simp [h]
  rw [pow_succ,mul_assoc,inv_mul_cancel₀ h,mul_one]

theorem paired (hl : 3<q) (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*b) :
    Harmonic q = 0 := by
  have h := extract (by simp [W]) eq (fun x => (x⁻¹)^3)
    (fun a b => by rw [mul_inv,mul_pow])
    (by simp only [cube_inv, inverse hl 2 (by decide)])
  have e : (∑ x : F, W l x * ((x⁻¹)⁻¹)^3) = T₂ l := by
    apply sum_congr rfl
    intro x _
    rw [W,inv_inv]
    by_cases hx : x=0
    · simp [hx]
    rw [mul_assoc,pow_succ' x 2,←mul_assoc x⁻¹,inv_mul_cancel₀ hx,one_mul,mul_comm]
  rw [e,right hl (cubic hl nl ne nm eq)] at h
  exact (mul_eq_zero.mp h).resolve_left (nonzero nl ne nm)

#print axioms paired

end
end Proofs.Beal.VariableOrbitOddDeepPair
