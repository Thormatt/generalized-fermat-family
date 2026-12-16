module

public import Proofs.Beal.VariableOrbitProjectDegree
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! # The exact degree of the norm of the interpolating section -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectNorm
open Polynomial VariableOrbitProjectDegree VariableOrbitProjectSection
noncomputable section

variable {R : Type*} [CommRing R] {g : ℕ}

/-- The leading term of the real part squared dominates the ordinate contribution. -/
theorem degree {f A B : R[X]} (hf : f.natDegree ≤ 2*g+1)
    (ha : A.Monic) (da : A.natDegree = (g+1)*g) (db : B.natDegree < g*g) :
    (A^2-f*B^2).Monic ∧ (A^2-f*B^2).natDegree = g*(2*g+2) := by
  have eq : (A^2).natDegree = g*(2*g+2) := by rw [ha.natDegree_pow,da]; ring
  have lt : (f*B^2).natDegree < (A^2).natDegree := by
    rw [eq]
    apply lt_of_le_of_lt natDegree_mul_le
    exact lt_of_le_of_lt (Nat.add_le_add hf (natDegree_pow_le_of_le 2 le_rfl))
      (by nlinarith)
  rw [natDegree_sub_eq_left_of_natDegree_lt lt,eq]
  refine ⟨?_,rfl⟩
  rw [Monic,leadingCoeff,natDegree_sub_eq_left_of_natDegree_lt lt,coeff_sub,
    coeff_eq_zero_of_natDegree_lt lt,sub_zero]
  exact (ha.pow _).coeff_natDegree

theorem norm_degree {f : R[X]} {z : QuadraticAlgebra R[X] f 0}
    (hf : f.natDegree ≤ 2*g+1)
    (ha : z.re.Monic) (da : z.re.natDegree = (g+1)*g) (db : z.im.natDegree < g*g) :
    z.norm.Monic ∧ z.norm.natDegree = g*(2*g+2) := by
  simpa only [QuadraticAlgebra.norm_def, zero_mul, add_zero, sq, mul_assoc]
    using degree hf ha da db

/-- Coefficients can first be sent to a field, even by a non-injective map. -/
theorem section_degree {k : Type*} [Field k] (ι : R →+* k) (π r : R)
    {f : k[X]} {G : R[X]} {A B : Fin (g+1) → R[X]}
    (hf : f.natDegree ≤ 2*g+1) (mon : G.Monic) (dg : G.natDegree = g)
    (ba : ∀ l, (A l).natDegree < g) (bb : ∀ l, (B l).natDegree < g)
    (last : B (Fin.last g) = 0) :
    let z : QuadraticAlgebra k[X] f 0 :=
      ⟨(base π r G A).map ι, (linear π r G B).map ι⟩
    z.norm.Monic ∧ z.norm.natDegree = g*(2*g+2) := by
  obtain ⟨ha,da⟩ := base_degree π r mon dg ba
  exact norm_degree hf (ha.map ι) ((ha.natDegree_map ι).trans da)
    (lt_of_le_of_lt natDegree_map_le (linear_lt π r dg bb last))

#print axioms degree
#print axioms norm_degree
#print axioms section_degree
end
end Proofs.Beal.VariableOrbitProjectNorm
