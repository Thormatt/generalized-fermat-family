module

public import Proofs.Beal.VariableOrbitBernoulliIntegral
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-! # Reduction of polynomials with rational coefficients integral at q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliPolynomial
open Polynomial
open VariableOrbitBernoulliIntegral (Red)

/-- Each rational coefficient has a denominator prime to q and the prescribed residue. -/
def RedPoly (q : ℕ) (f : ℚ[X]) (F : (ZMod q)[X]) : Prop :=
  ∀ n : ℕ, Red q (f.coeff n) (F.coeff n)

namespace RedPoly
variable {q : ℕ} [Fact q.Prime] {f g : ℚ[X]} {F G : (ZMod q)[X]}

theorem zero : RedPoly q 0 0 := by
  intro i
  rw [coeff_zero,coeff_zero]
  exact Red.zero

theorem one : RedPoly q 1 1 := by
  intro i
  rw [coeff_one,coeff_one]
  split
  · exact Red.one
  · exact Red.zero

theorem X : RedPoly q Polynomial.X Polynomial.X := by
  intro i
  rw [coeff_X,coeff_X]
  split
  · exact Red.one
  · exact Red.zero

theorem C {x : ℚ} {y : ZMod q} (h : Red q x y) :
    RedPoly q (Polynomial.C x) (Polynomial.C y) := by
  intro i
  rw [coeff_C,coeff_C]
  split
  · exact h
  · exact Red.zero

theorem monomial (n : ℕ) {x : ℚ} {y : ZMod q} (h : Red q x y) :
    RedPoly q (Polynomial.monomial n x) (Polynomial.monomial n y) := by
  intro i
  rw [coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply]
  split
  · exact h
  · exact Red.zero

theorem add (a : RedPoly q f F) (b : RedPoly q g G) : RedPoly q (f+g) (F+G) := by
  intro i
  rw [coeff_add,coeff_add]
  exact (a i).add (b i)

theorem neg (a : RedPoly q f F) : RedPoly q (-f) (-F) := by
  intro i
  rw [coeff_neg,coeff_neg]
  exact (a i).neg

theorem sub (a : RedPoly q f F) (b : RedPoly q g G) : RedPoly q (f-g) (F-G) := by
  intro i
  rw [coeff_sub,coeff_sub]
  exact (a i).sub (b i)

theorem mul (a : RedPoly q f F) (b : RedPoly q g G) : RedPoly q (f*g) (F*G) := by
  intro i
  rw [coeff_mul,coeff_mul]
  exact Red.sum _ fun j _ => (a j.1).mul (b j.2)

theorem pow (a : RedPoly q f F) (n : ℕ) : RedPoly q (f^n) (F^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem sum {ι : Type*} (s : Finset ι) {u : ι → ℚ[X]} {v : ι → (ZMod q)[X]}
    (h : ∀ i ∈ s, RedPoly q (u i) (v i)) :
    RedPoly q (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  intro n
  rw [finsetSum_coeff,finsetSum_coeff]
  exact Red.sum s fun i hi => h i hi n

theorem prod {ι : Type*} (s : Finset ι) {u : ι → ℚ[X]} {v : ι → (ZMod q)[X]}
    (h : ∀ i ∈ s, RedPoly q (u i) (v i)) :
    RedPoly q (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem degree_le (a : RedPoly q f F) : F.natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h := a n
  rw [coeff_eq_zero_of_natDegree_lt hn] at h
  exact h.unique Red.zero

theorem leading (a : RedPoly q f F) (hf : f.Monic) : F.coeff f.natDegree = 1 := by
  have h := a f.natDegree
  rw [hf.coeff_natDegree] at h
  exact h.unique Red.one

theorem degree (a : RedPoly q f F) (hf : f.Monic) : F.natDegree = f.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero a.degree_le (by rw [a.leading hf]; exact one_ne_zero)

theorem monic (a : RedPoly q f F) (hf : f.Monic) : F.Monic := by
  rw [Monic,←coeff_natDegree,a.degree hf]
  exact a.leading hf

#print axioms X
#print axioms C
#print axioms monomial
#print axioms sum
#print axioms prod
#print axioms degree
#print axioms monic

end RedPoly
end Proofs.Beal.VariableOrbitBernoulliPolynomial
