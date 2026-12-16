module

public import Proofs.Beal.VariableOrbitProjectVandermonde
public import Proofs.Beal.VariableOrbitProjectLift
import Mathlib.Tactic

/-! # Lift the residue interpolation solution over a complete local ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectInterpolation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectVandermonde MvPolynomial
variable {R K : Type*} [CommRing R] [Field K] {g : ℕ}

/-- The exact affine system required of the 2g(q+1) coefficient equations. -/
def affine (α H : Fin g → K) (c : K) (d W : Fin g → K) (r : All g) :
    MvPolynomial (All g) K :=
  C (offset W r) + ∑ s, C (full α H c d r s) * X s

variable {α H : Fin g → K} {c : K} {d W : Fin g → K}

theorem initial (α H : Fin g → K) (hc : c ≠ 0) (nd : ∀ i, d i ≠ 0)
    (W : Fin g → K) (r : All g) :
    eval (start c d W) (affine α H c d W r) = 0 := by
  simp only [affine,map_add,map_mul,map_sum,eval_C,eval_X]
  exact start_solution α H hc nd W r

variable {π : R} [IsAdicComplete (Ideal.span {π}) R] {red : R →+* K}

/-- The lifted coordinates satisfy all equations, with the prescribed
first digits including U_i congruent to W_i/c. -/
theorem lift (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (inj : Function.Injective α) (nz : ∀ i, H i ≠ 0) (hc : c ≠ 0)
    (nd : ∀ i, d i ≠ 0)
    {F : All g → MvPolynomial (All g) R}
    (h : ∀ r, map red (F r) = affine α H c d W r) :
    ∃ x : All g → R, (∀ s, red (x s) = start c d W s) ∧ ∀ r, eval x (F r) = 0 := by
  unfold affine at h
  refine VariableOrbitProjectLift.lift surj ker h (full_bijective inj nz hc nd).2
    (start c d W) ?_
  intro r
  rw [h]
  exact initial α H hc nd W r

#print axioms initial
#print axioms lift

end
end Proofs.Beal.VariableOrbitProjectInterpolation
