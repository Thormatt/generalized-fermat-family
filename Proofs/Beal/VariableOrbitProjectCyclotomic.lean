module

public import Proofs.Beal.VariableOrbitProjectSimple
public import Proofs.Beal.VariableOrbitProjectIntegral
import Mathlib.Tactic

/-! # Integral interpolation on the translated cyclotomic chart -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectCyclotomic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableOrbitProjectRoots VariableOrbitProjectSimple
open VariableOrbitProjectSection (base linear)
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {g s : ℕ}
    [Fact (2*g+1).Prime] {ξ c : R} [IsAdicComplete (Ideal.span {1-ξ}) R]
    {red : R →+* K} (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (deep : 2 ≤ s)

omit [IsDomain R] [IsAdicComplete (Ideal.span {1-ξ}) R] in
theorem one (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x) : red ξ = 1 := by
  have h := (ker _).mpr (dvd_refl (1-ξ))
  rw [map_sub,map_one,sub_eq_zero] at h
  exact h.symm

include surj ker hξ deep

theorem explicit (ram : ((2*g+1:ℕ):R) = (1-ξ)^(2*g)*c) (unit : red c ≠ 0)
    (W : Fin g → R) :
    ∃ (u : Fin g → R) (A B : Fin (g+1) → R[X]) (z : Fin g → R[X]),
      (∀ l, (A l).natDegree < g) ∧ (∀ l, (B l).natDegree < g) ∧
      B (Fin.last g) = 0 ∧ ∀ i,
        red (u i) = red (W i) / red c ∧ (z i).map red = C (red (root ξ i.val)) ∧
        (z i).natDegree ≤ 2*g+1 ∧
        (X-C ((1-ξ)^s*u i))^(2*g+1)*(X+C ((1-ξ)^(s+2*g)*W i)) ∣
          (G ξ g * H ξ g).comp (z i) - C (1-ξ) * X^2 ∧
        (X-C ((1-ξ)^s*u i))^(2*g+1)*(X+C ((1-ξ)^(s+2*g)*W i)) ∣
          (base (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) A).comp (z i) + X*(linear (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) B).comp (z i) := by
  have eq := one ker
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ eq
  exact VariableOrbitProjectIntegral.solve (α:=fun i : Fin g => root ξ i.val)
    (G:=G ξ g) (H:=H ξ g) surj ker deep ram unit (eval_root ξ)
    (inj eq) (live eq) (simple eq) W

/-- The primitive root, residue map and completeness suffice. Both the
residue characteristic and the ramification unit are derived. -/
theorem solve (W : Fin g → R) :
    ∃ (u : Fin g → R) (A B : Fin (g+1) → R[X]) (z : Fin g → R[X]),
      (∀ l, (A l).natDegree < g) ∧ (∀ l, (B l).natDegree < g) ∧
      B (Fin.last g) = 0 ∧ ∀ i,
        red (u i) = red (W i) / red (scale ξ g) ∧ (z i).map red = C (red (root ξ i.val)) ∧
        (z i).natDegree ≤ 2*g+1 ∧
        (X-C ((1-ξ)^s*u i))^(2*g+1)*(X+C ((1-ξ)^(s+2*g)*W i)) ∣
          (G ξ g * H ξ g).comp (z i) - C (1-ξ) * X^2 ∧
        (X-C ((1-ξ)^s*u i))^(2*g+1)*(X+C ((1-ξ)^(s+2*g)*W i)) ∣
          (base (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) A).comp (z i) + X*(linear (1-ξ) ((1-ξ)^(s+2*g)) (G ξ g) B).comp (z i) := by
  have eq := one ker
  let _ : CharP K (2*g+1) := VariableOrbitProjectSimple.char hξ eq
  exact explicit surj ker hξ deep (ramification hξ) (scale_ne eq) W

#print axioms one
#print axioms explicit
#print axioms solve

end
end Proofs.Beal.VariableOrbitProjectCyclotomic
