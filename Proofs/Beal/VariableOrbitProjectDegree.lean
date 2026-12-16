module

public import Proofs.Beal.VariableOrbitProjectSection
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! # Degrees of the two interpolating polynomials -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDegree
open Finset Polynomial VariableOrbitProjectSection
noncomputable section

variable {R : Type*} [CommRing R] {g : ℕ}
    (π r : R) {G : R[X]} {A B : Fin (g+1) → R[X]}

/-- Each coefficient block contributes strictly less than the next power of G. -/
theorem column {l : Fin (g+1)} (degree : G.natDegree = g)
    (bound : (A l).natDegree < g) :
    (C π^(g+1-l.val) * G^l.val * A l).natDegree < (l.val+1)*g := by
  rw [←C_pow, mul_assoc]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt natDegree_mul_le
  rw [add_mul,one_mul]
  exact Nat.add_lt_add_of_le_of_lt (natDegree_pow_le_of_le _ degree.le) bound

theorem correction (degree : G.natDegree = g) (bound : ∀ l, (A l).natDegree < g) :
    (linear π r G A).natDegree < (g+1)*g := by
  have pos : 0<g := (Nat.zero_le _).trans_lt (bound 0)
  have hp : 0<(g+1)*g := by positivity
  apply Nat.lt_of_le_pred hp
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact Nat.le_pred_of_lt ((column π degree (bound l)).trans_le
    (Nat.mul_le_mul_right g l.isLt))

/-- The coefficient of the ordinate has a stronger bound since its last row vanishes. -/
theorem linear_lt (degree : G.natDegree = g) (bound : ∀ l, (B l).natDegree < g)
    (last : B (Fin.last g) = 0) :
    (linear π r G B).natDegree < g*g := by
  have pos : 0<g := (Nat.zero_le _).trans_lt (bound 0)
  have hp : 0<g*g := by positivity
  apply Nat.lt_of_le_pred hp
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro l _
  by_cases h : l.val < g
  · exact Nat.le_pred_of_lt ((column π degree (bound l)).trans_le (Nat.mul_le_mul_right g h))
  have eq : l = Fin.last g := Fin.ext (show l.val = g by omega)
  simp [eq,last]

theorem base_degree (mon : G.Monic) (degree : G.natDegree = g)
    (bound : ∀ l, (A l).natDegree < g) :
    (base π r G A).Monic ∧ (base π r G A).natDegree = (g+1)*g := by
  have eq : (G^(g+1)).natDegree = (g+1)*g := by rw [mon.natDegree_pow,degree]
  have lt := (correction π r degree bound).trans_eq eq.symm
  constructor
  · rw [base,Monic,leadingCoeff,natDegree_add_eq_left_of_natDegree_lt lt,
      coeff_add,coeff_eq_zero_of_natDegree_lt lt,add_zero]
    exact (mon.pow _).coeff_natDegree
  rw [base,natDegree_add_eq_left_of_natDegree_lt lt,eq]

#print axioms column
#print axioms correction
#print axioms linear_lt
#print axioms base_degree
end
end Proofs.Beal.VariableOrbitProjectDegree
