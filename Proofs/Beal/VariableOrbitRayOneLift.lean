module

public import Proofs.Beal.VariableOrbitRayOneRadical
import Mathlib.Tactic

/-! # Lifting an automorphism preserving a line of Kummer classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneLift

open NumberField Polynomial VariableCover VariableLocalization
open VariableOrbitMotionSign (rad irred)
open VariableExclusion (powerClass)
open VariableOrbitRayOneRadical (root root_pow roots)
noncomputable section
set_option maxHeartbeats 1100000

variable {q : ℕ} [Fact q.Prime] {E : Type*} [Field E] {x : Eˣ} {ξ : E}
    (L : Type*) [Field L] [NumberField L] [Algebra E L] [IsSplittingField E L (rad q x)]
    (hξ : IsPrimitiveRoot ξ q) (nx : powerClass q x ≠ 1)
    (σ : E ≃+* E) {r : ℕ}
    (eig : powerMap q σ.toRingHom (powerClass q x) = powerClass q x ^ r)

include eig in
theorem equation : ∃ d : E, σ (x:E) = (x:E)^r * d^q := by
  let u := Units.map σ.toMonoidHom x
  have e : powerClass q (u / x^r) = 1 := by
    rw [_root_.map_div,map_pow,div_eq_one]
    exact eig
  obtain ⟨d,hd⟩ := (VariableDetection.trivial_iff q _).mp e
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val] at hd
  exact ⟨d, ((div_eq_iff (pow_ne_zero _ x.ne_zero)).mp hd).trans (mul_comm _ _)⟩

include hξ nx eig in
theorem lift : ∃ ρ : L ≃+* L, (∀ b, ρ (algebraMap E L b) = algebraMap E L (σ b)) ∧
    ∃ d : E, ρ (root q x L) = root q x L ^ r * algebraMap E L d := by
  obtain ⟨d,hd⟩ := equation σ eig
  let ι := algebraMap E L
  let i := ι.comp σ.toRingHom
  let y := root q x L ^ r * ι d
  have hy : y ^ q = i (x:E) := by
    change (root q x L ^ r * ι d)^q = ι (σ (x:E))
    rw [hd,map_mul,map_pow,map_pow,mul_pow,pow_right_comm (root q x L),root_pow]
  obtain ⟨u,base,atRoot⟩ := VariableOrbitMotionSign.lift x i y hy
  let e := adjoinRootXPowSubCEquiv (roots hξ) (irred x nx) (root_pow L)
  let φ := (u.comp e.symm.toRingEquiv.toRingHom).toRatAlgHom
  let ρ := AlgEquiv.ofBijective φ ((Algebra.IsAlgebraic.of_finite ℚ L).algHom_bijective₂ φ φ).1
  refine ⟨ρ.toRingEquiv,?_,d,?_⟩
  · intro b
    change u (e.symm (algebraMap E L b)) = i b
    rw [e.symm.commutes,base]
  · change u (e.symm (root q x L)) = y
    rw [show e.symm (root q x L) = AdjoinRoot.root (rad q x) from
      adjoinRootXPowSubCEquiv_symm_eq_root (roots hξ) (irred x nx) (root_pow L),atRoot]

#print axioms lift

end
end Proofs.Beal.VariableOrbitRayOneLift
