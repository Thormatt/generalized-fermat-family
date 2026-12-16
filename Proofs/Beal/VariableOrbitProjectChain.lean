module

public import Proofs.Beal.VariableOrbitProjectKernel
import Mathlib.Tactic

/-! # The negative division tower remains in the Frobenius norm kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectChain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSplitThirdChain (D)
open VariableOrbitProjectKernel (Cyclic norm compatible commute)
variable {J L : Type*} [CommGroup J] [CommGroup L] {q d : ℕ}
  {ρ φ j : J →* J} {τ ψ : L →* L}

theorem transport {f : J →* L} (h : Function.Semiconj f ρ τ) (n : ℕ) (x : J) :
    f (norm ρ n x) = norm τ n (f x) := by
  induction n generalizing x with
  | zero => rw [VariableOrbitProjectKernel.zero, map_one,VariableOrbitProjectKernel.zero]
  | succ n ih =>
    rw [VariableOrbitProjectKernel.step,VariableOrbitProjectKernel.step,map_mul,ih,h x]

theorem norm_commute (h : Function.Commute j φ) (m n : ℕ) :
    Function.Commute (norm j m) (norm φ n) :=
  compatible (compatible h.symm m).symm n

theorem stay (c : Cyclic q 2 ρ j)
    (r : Function.Commute ρ φ) (h : Function.Commute j φ)
    {x : J} {n : ℕ} (neg : norm j 2 x=1) (proj : norm φ d ((D ρ)^[n] x)=1) :
    norm φ d x=1 := by
  apply c.powers n
  · rw [norm_commute h 2 d x,neg,map_one]
  · rw [map_one]
  rw [(compatible (commute r) d).iterate_left n x,proj]
  exact (Function.iterate_fixed (map_one (D ρ)) n).symm

theorem localize {f : J →* L} (turn : Function.Semiconj f ρ τ)
    (frob : Function.Semiconj f φ ψ) (cy : Cyclic q d τ ψ)
    {x : J} {y : L} {n : ℕ} (proj : norm φ d x=1) (localProj : norm ψ d y=1)
    (eq : f ((D ρ)^[n] x)=(D τ)^[n] y) : f x=y := by
  have step : Function.Semiconj f (D ρ) (D τ) := by
    intro z
    change f (z/ρ z) = f z / τ (f z)
    rw [map_div,turn z]
  exact cy.powers n (by rw [← transport frob,proj,map_one]) localProj
    ((step.iterate_right n x).symm.trans eq)

theorem compare {f : J →* L} (turn : Function.Semiconj f ρ τ)
    (frob : Function.Semiconj f φ ψ) (cy : Cyclic q d τ ψ)
    {x : J} {y : L} {n m : ℕ} (proj : norm φ d x=1) (localProj : norm ψ d y=1)
    (eq : f ((D ρ)^[n] x)=(D τ)^[n+m] y) : f x=(D τ)^[m] y := by
  rw [Function.iterate_add_apply] at eq
  apply localize turn frob cy proj _ eq
  rw [(compatible (commute cy.comm) d).symm.iterate_right m y,localProj]
  exact Function.iterate_fixed (map_one (D τ)) m

#print axioms stay
#print axioms compare

end
end Proofs.Beal.VariableOrbitProjectChain
