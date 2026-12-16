module

public import Proofs.Beal.VariableOrbitShiftSquare
import Mathlib.Tactic

/-! # Clearing denominators and extracting the constant coefficient

Multiplication by the fourth power of the argument removes all
negative exponents. The resulting eighth-degree identity retains
the contribution at one, so we can sum over the whole cyclic group.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLaurent
open Finset
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayWildAxis (delta)
open VariableOrbitRayOddConvolution (orthogonal)
open VariableOrbitShiftTransform (phase_pow)
noncomputable section
set_option maxHeartbeats 1100000

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] {w : K}
local notation "P" => ZMod p

theorem clear {x C A : K} (nx : x ≠ 0)
    (h : C^2 * delta x^4 = A^2 * (delta x^2 - 4*delta x)) :
    C^2 * (1-x)^8 = A^2 * (x^2 - 2*x^4 + x^6) := by
  have lhs : delta x^4*x^4 = (1-x)^8 := by
    rw [delta]
    field_simp
    ring
  have rhs : (delta x^2 - 4*delta x)*x^4 = x^2 - 2*x^4 + x^6 := by
    rw [delta]
    field_simp
    ring
  rw [←lhs,←rhs,←mul_assoc,h,mul_assoc]

def coeff (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] (j : ℕ) : K :=
  if p ∣ j then (p:K) else 0

theorem monomial (hw : IsPrimitiveRoot w p) (j : ℕ) :
    ∑ u : P, phase w u ^ j = coeff p K j := by
  simp only [phase_pow hw.pow_eq_one]
  simp only [orthogonal hw,coeff,ZMod.natCast_eq_zero_iff]

theorem eighth (hw : IsPrimitiveRoot w p) :
    ∑ u : P, (1-phase w u)^8 =
      (p:K) - 8*coeff p K 1 + 28*coeff p K 2 - 56*coeff p K 3 +
      70*coeff p K 4 - 56*coeff p K 5 + 28*coeff p K 6 - 8*coeff p K 7 +
      coeff p K 8 := by
  have poly (x : K) : (1-x)^8 =
      1 - 8*x^1 + 28*x^2 - 56*x^3 + 70*x^4 - 56*x^5 + 28*x^6 - 8*x^7 + x^8 := by
    ring
  simp only [poly,sum_add_distrib,sum_sub_distrib,←mul_sum,monomial hw,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]

theorem sixth (hw : IsPrimitiveRoot w p) :
    ∑ u : P, (phase w u ^ 2 - 2 * phase w u ^ 4 + phase w u ^ 6) =
      coeff p K 2 - 2 * coeff p K 4 + coeff p K 6 := by
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,monomial hw]

#print axioms clear
#print axioms eighth
#print axioms sixth

end
end Proofs.Beal.VariableOrbitShiftLaurent
