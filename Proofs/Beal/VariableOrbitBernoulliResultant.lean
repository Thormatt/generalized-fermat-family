module

public import Proofs.Beal.VariableOrbitBernoulliSylvester
public import Proofs.Beal.VariableOrbitBernoulliDeterminant
import Mathlib.Tactic

/-! # Rational resultant criterion with degree drop in the second polynomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliResultant
open Polynomial
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliPolynomial (RedPoly)
open VariableOrbitBernoulliDeterminant (num nonzero)

theorem enlarge {R : Type*} [CommRing R] {F G : R[X]} (hF : F.Monic)
    {n : ℕ} (h : G.natDegree ≤ n) :
    resultant F G F.natDegree n = resultant F G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [resultant_add_right_deg F G _ _ k le_rfl, hF.coeff_natDegree, one_pow, one_mul]

variable {q : ℕ} [Fact q.Prime] {f g : ℚ[X]} {F G : (ZMod q)[X]}
    (a : RedPoly q f F) (b : RedPoly q g G) (hf : f.Monic)
include a b hf

/-- The natural degrees on both sides are used independently. The second
polynomial may even vanish identically after reduction. -/
theorem reduce : Red q (resultant f g) (resultant F G) := by
  have h := VariableOrbitBernoulliSylvester.reduce a b f.natDegree g.natDegree
  have e : resultant F G f.natDegree g.natDegree = resultant F G := by
    rw [←a.degree hf]
    exact enlarge (a.monic hf) b.degree_le
  rw [e] at h
  exact h

theorem numerator :
    ((resultant f g).num : ZMod q) = resultant F G * (resultant f g).den ∧
      ((resultant f g).den : ZMod q) ≠ 0 :=
  num (reduce a b hf)

theorem criterion :
    (¬ (q:ℤ) ∣ (resultant f g).num) ↔ IsCoprime F G := by
  rw [nonzero (reduce a b hf), ←isUnit_iff_ne_zero, isUnit_resultant_iff_isCoprime (a.monic hf)]

#print axioms enlarge
#print axioms reduce
#print axioms numerator
#print axioms criterion

end Proofs.Beal.VariableOrbitBernoulliResultant
