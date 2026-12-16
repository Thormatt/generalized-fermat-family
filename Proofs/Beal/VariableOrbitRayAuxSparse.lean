module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-! # Polynomial interpolation modulo a nonprime ideal generator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxSparse
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
variable {R I : Type*} [CommRing R] [Nontrivial R] {u : R} {w : I → R}

/-- A polynomial congruence on sufficiently many inputs with invertible
pairwise differences extends to the whole ring. There is no field or
reducedness assumption on the quotient by u. -/
theorem extend (s : Finset I) (f : R[X]) (small : f.natDegree < s.card)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime u (w i-w j))
    (root : ∀ i ∈ s, u ∣ f.eval (w i)) : ∀ x, u ∣ f.eval x := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp at small
  | @insert i s hi ih =>
    have ri := root i (mem_insert_self _ _)
    by_cases z : f.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero z,eval_C] at ri
      intro x
      rwa [eq_C_of_natDegree_eq_zero z,eval_C]
    let g := f /ₘ (X-C (w i))
    have eq (x : R) : f.eval (w i)+(x-w i)*g.eval x = f.eval x := by
      have h := modByMonic_add_div f (X-C (w i))
      rw [modByMonic_X_sub_C_eq_C_eval] at h
      simpa only [eval_add,eval_C,eval_mul,eval_sub,eval_X] using congrArg (eval x) h
    have gsmall : g.natDegree < s.card := by
      rw [card_insert_of_notMem hi] at small
      unfold g
      rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
      omega
    have step (j : I) (hj : j ∈ s) : u ∣ g.eval (w j) := by
      have cop := sep j (mem_insert_of_mem hj) i (mem_insert_self _ _)
        (fun e => hi (e ▸ hj))
      apply cop.dvd_of_dvd_mul_left
      have r := root j (mem_insert_of_mem hj)
      rw [←eq (w j)] at r
      exact (dvd_add_right ri).mp r
    have all := ih g gsmall (fun i a j b => sep i (mem_insert_of_mem a)
      j (mem_insert_of_mem b)) step
    intro x
    rw [← eq]
    exact dvd_add ri (dvd_mul_of_dvd_right (all x) _)

#print axioms extend

end
end Proofs.Beal.VariableOrbitRayAuxSparse
