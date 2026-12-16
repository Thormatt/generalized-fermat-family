module

public import Proofs.Beal.VariableOrbitProjectNorm
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # Comparing the polynomial of projected points with the norm

A coincident pair of abscissae contributes both multiplicities. The
comparison requires no assumption of distinctness or of separability.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectLength
open Polynomial
noncomputable section

variable {k : Type*} [Field k] {g : ℕ}

def divisor (q : ℕ) (a b : Fin g → k) : k[X] :=
  ∏ i, (X-C (a i))^q * (X-C (b i))

theorem monic (q : ℕ) (a b : Fin g → k) : (divisor q a b).Monic :=
  monic_prod_of_monic _ _ fun _ _ => ((monic_X_sub_C _).pow _).mul (monic_X_sub_C _)

theorem length (q : ℕ) (a b : Fin g → k) : (divisor q a b).natDegree = g*(q+1) := by
  rw [divisor, natDegree_prod_of_monic _ _
    (fun _ _ => ((monic_X_sub_C _).pow _).mul (monic_X_sub_C _))]
  have elem (i : Fin g) : ((X-C (a i))^q * (X-C (b i))).natDegree = q+1 := by
    rw [natDegree_mul ((monic_X_sub_C _).pow _).ne_zero (monic_X_sub_C _).ne_zero,
      (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one]
  simp [elem]

/-- Every projected factor is counted with its full exponent, so there
is no remaining nonconstant factor even for a repeated root of the norm. -/
theorem equal {q : ℕ} {a b : Fin g → k} {P : k[X]}
    (hp : P.Monic) (deg : P.natDegree ≤ g*(q+1)) (dv : divisor q a b ∣ P) :
    divisor q a b = P := by
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff dv
  · rwa [length]
  · exact (monic _ _ _).trans hp.symm

#print axioms monic
#print axioms length
#print axioms equal
end
end Proofs.Beal.VariableOrbitProjectLength
