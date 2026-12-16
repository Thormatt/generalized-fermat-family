module

public import Proofs.Beal.VariableOrbitBernoulliPolynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # Reduction of the full Sylvester determinant at fixed sizes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliSylvester
open Polynomial
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
variable {q : ℕ} [Fact q.Prime]

theorem prod {ι : Type*} (s : Finset ι) {u : ι → ℚ} {v : ι → ZMod q}
    (h : ∀ i ∈ s, Red q (u i) (v i)) : Red q (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  have t : RedPoly q (∏ i ∈ s, C (u i)) (∏ i ∈ s, C (v i)) :=
    RedPoly.prod s fun i hi => RedPoly.C (h i hi)
  rw [←map_prod,←map_prod] at t
  simpa only [coeff_C_zero] using t 0

theorem determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℚ} {B : Matrix ι ι (ZMod q)}
    (h : ∀ i j, Red q (A i j) (B i j)) : Red q A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact Red.sum _ fun σ _ => (Red.intCast _).mul (prod _ fun i _ => h (σ i) i)

variable {f g : ℚ[X]} {F G : (ZMod q)[X]}

theorem entries (a : RedPoly q f F) (b : RedPoly q g G) (m n : ℕ)
    (i j : Fin (m + n)) : Red q (sylvester f g m n i j) (sylvester F G m n i j) := by
  induction j using Fin.addCases
  · simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · exact b _
    · exact Red.zero
  · simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · exact a _
    · exact Red.zero

/-- This identity holds even if the four polynomials have different degrees. -/
theorem reduce (a : RedPoly q f F) (b : RedPoly q g G) (m n : ℕ) :
    Red q (resultant f g m n) (resultant F G m n) :=
  determinant (entries a b m n)

#print axioms prod
#print axioms determinant
#print axioms entries
#print axioms reduce

end Proofs.Beal.VariableOrbitBernoulliSylvester
