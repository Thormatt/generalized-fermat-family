module

public import Proofs.Beal.VariableOrbitRayOneCross
import Mathlib.Tactic

/-! # The tame and sign lifts in weight one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneActions

open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitMotionSign (rad)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 1100000

variable {q : ℕ} [hq : Fact q.Prime] {E : Type*} [Field E] {x : Eˣ} {ξ : E}
    (L : Type*) [Field L] [NumberField L] [Algebra E L] [IsSplittingField E L (rad q x)]
    (hξ : IsPrimitiveRoot ξ q) (nx : powerClass q x ≠ 1) (σ : E ≃+* E)

private theorem pred_inv {A : Type*} [Group A] {a : A} (ha : a^q = 1) : a^(q-1) = a⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,Nat.sub_add_cancel hq.out.pos,ha]

include hξ nx

/-- Equal exponents on the root of unity and on the radical class. -/
theorem commute {r : ℕ} (hs : σ ξ = ξ ^ r)
    (eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ r) :
    ∃ ρ : L ≃+* L, (∀ b, ρ (algebraMap E L b) = algebraMap E L (σ b)) ∧
      ∀ (τ : Gal(L/E)) z, ρ (τ z) = τ (ρ z) := by
  obtain ⟨ρ,base,h⟩ := VariableOrbitRayOneCross.all L hξ nx σ hs eig
  refine ⟨ρ,base,?_⟩
  simpa only [pow_one] using h 1 1 (Nat.ModEq.refl _)

/-- The radical class is inverted and the root of unity is fixed. -/
theorem invert (fix : σ ξ = ξ)
    (sign : powerMap q σ.toRingHom (powerClass q x) = (powerClass q x)⁻¹) :
    ∃ ρ : L ≃+* L, (∀ b, ρ (algebraMap E L b) = algebraMap E L (σ b)) ∧
      ∀ (τ : Gal(L/E)) z, ρ (τ z) = τ⁻¹ (ρ z) := by
  have hs : σ ξ = ξ^1 := by rw [fix,pow_one]
  have eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ (q-1) :=
    sign.trans (pred_inv (VariableKernel.classes_exponent _)).symm
  obtain ⟨ρ,base,h⟩ := VariableOrbitRayOneCross.cross L hξ nx σ hs eig
  refine ⟨ρ,base,fun τ z => ?_⟩
  have eq := h τ⁻¹ z
  rw [pred_inv (VariableOrbitRayOneRadical.period L hξ nx τ⁻¹),inv_inv,pow_one] at eq
  exact eq

#print axioms commute
#print axioms invert

end
end Proofs.Beal.VariableOrbitRayOneActions
