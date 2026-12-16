module

public import Proofs.Beal.VariableOrbitProjectOrigin
import Mathlib.Tactic

/-! # Identifying a translated point in the first residue disk -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectInitial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial VariableOrbitProjectRoots VariableOrbitProjectDiskExist
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {red : R →+* K}
variable {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R}

/-- Exact evaluation after translation. Cancelling the ramified scaling
recovers the curve equation in the new coordinates. -/
theorem curve (hξ : IsPrimitiveRoot ξ (2*g+1)) {u w : R}
    (hu : (1+(1-ξ)*u)^(2*g+1) = 1-((1-ξ)^(g+1)*w)^2) :
    (G ξ g * H ξ g).eval u = (1-ξ)*w^2 := by
  have nz : 1-ξ ≠ 0 := sub_ne_zero.mpr (hξ.ne_one hp.out.one_lt).symm
  have he := congrArg (Polynomial.eval u) (VariableOrbitProjectRoots.factor hξ)
  rw [eval_mul]
  simp only [eval_mul,eval_pow,eval_C,eval_sub,eval_one,eval_add,eval_X,hu] at he
  rw [sub_sub_cancel,mul_pow,←pow_mul,
    show (g+1)*2=2*g+1+1 by omega,pow_succ (1-ξ) (2*g+1),mul_assoc] at he
  exact mul_left_cancel₀ (pow_ne_zero _ nz) he

variable [IsAdicComplete (Ideal.span {1-ξ}) R]

/-- A displacement divisible by the square of the uniformizer has
translated coordinate of residue zero. -/
theorem identify (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ 1-ξ ∣ x)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) {i : Fin g} (hi : i.val = 0)
    {u w : R} (deep : (1-ξ)^2 ∣ u-1)
    (point : u^(2*g+1) = 1-((1-ξ)^(g+1)*w)^2) :
    1 + (1-ξ)*abscissa surj ker hξ i w = u := by
  obtain ⟨b,hb⟩ := deep
  have eq : u = 1+(1-ξ)*((1-ξ)*b) := by rw [←mul_assoc,←sq,←hb,add_sub_cancel]
  rw [eq] at point
  have hz : red ((1-ξ)*b) = red (root ξ i.val) := by
    rw [(ker _).mpr (dvd_mul_right _ _),hi]
    simp [root]
  have he := (disk surj ker hξ i w).unique (disk surj ker hξ i w).exists.choose_spec
    ⟨hz,curve hξ point⟩
  exact (congrArg (fun t => 1+(1-ξ)*t) he).trans eq.symm

#print axioms curve
#print axioms identify

end
end Proofs.Beal.VariableOrbitProjectInitial
