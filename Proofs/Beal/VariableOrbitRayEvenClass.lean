module

public import Proofs.Beal.VariableOrbitRayEvenIdeal
import Mathlib.Tactic

/-! # The ideal class retains the tame eigenvalue -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayEvenClass
open NumberField FractionalIdeal VariableClassAction VariableCover VariableLocalization
open VariableQuotient (FI)
open VariableExclusion (Admissible powerClass)
open VariableOrbitRayEvenIdeal (root killed inverted principal)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000

variable {E : Type*} [Field E] [NumberField E] {q : ℕ} [NeZero q]
    {J : E ≃+* E} {x : Eˣ} {I : (FI E)ˣ}
    (σ : E ≃+* E) {d : ℕ}

theorem eigen (eq : (I : FI E)^q = spanSingleton (𝓞 E)⁰ (x:E))
    (eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ d) :
    action E σ (ClassGroup.mk E I) = (ClassGroup.mk E I)^d := by
  let y := Units.map σ.toMonoidHom x / x^d
  have zero : powerClass q y = 1 := by
    rw [show y = Units.map σ.toMonoidHom x / x^d from rfl,
      _root_.map_div,map_pow,div_eq_one]
    exact eig
  obtain ⟨z,hz⟩ := (VariableDetection.trivial_iff q y).mp zero
  rw [show y = Units.map σ.toMonoidHom x / x^d from rfl,
    Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hz
  change σ (x:E) / (x:E)^d = z^q at hz
  have h := VariableOrbitRayQuotientAction.difference σ eq d
  rw [hz,map_pow] at h
  have exactRoot := VariableOrbitRayEvenIdeal.unique (ideal E σ I / I^d).ne_zero h
  rw [action_mk,←map_pow,←div_eq_one,←map_div,ClassGroup.mk_eq_one_iff]
  exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨z,exactRoot⟩

/-- At any weight we either have a nontrivial class with both symmetries
or a unit representative of the original power class. -/
theorem alternative (good : Admissible q J x)
    (eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ d) :
    (∃ C : ClassGroup (𝓞 E), C ≠ 1 ∧ C^q = 1 ∧
      action E J C = C⁻¹ ∧ action E σ C = C^d) ∨
    ∃ u : (𝓞 E)ˣ, powerClass q x = powerClass q (VariableDetection.asUnit E u) := by
  obtain ⟨I,eq⟩ := root good
  by_cases h : ClassGroup.mk E I = 1
  · obtain ⟨u,z,hz⟩ := principal eq h
    right
    refine ⟨u,div_eq_one.mp ?_⟩
    rw [← _root_.map_div (powerClass q) x (VariableDetection.asUnit E u)]
    apply (VariableDetection.trivial_iff q _).mpr
    refine ⟨z,?_⟩
    rw [Units.val_div_eq_div_val,hz]
    exact mul_div_cancel_left₀ _ ((VariableDetection.asUnit E u).ne_zero)
  exact .inl ⟨_,h,killed eq,inverted eq good,eigen σ eq eig⟩

#print axioms eigen
#print axioms alternative

end
end Proofs.Beal.VariableOrbitRayEvenClass
