module

public import Proofs.Beal.VariableOrbitRayQuotientAction
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Support of a root ideal of the signed cyclotomic quotient

A nonzero factor has to lie under a vanishing linear factor. Above p
the quotient is inverted by conjugation but the valuation is fixed.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiSupport
open NumberField FractionalIdeal IsDedekindDomain
open VariableQuotient (FI)
open VariableOrbitRayQuotientAction (X)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {p q : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {z : K} {a b : ℤ} {I : (FI K)ˣ}

omit [IsCMField K] [IsCyclotomicExtension {p} ℚ K] in
theorem linear_unit (hz : IsPrimitiveRoot z p) (P : HeightOneSpectrum (𝓞 K))
    (unit : (a:𝓞 K)+b*hz.toInteger ∉ P.asIdeal) :
    P.valuation K ((a:K)+b*z)=1 := by
  have u := HeightOneSpectrum.intValuation_eq_one_iff.mpr unit
  rw [←P.valuation_of_algebraMap (K:=K)] at u
  change P.valuation K (algebraMap (𝓞 K) K ((a:𝓞 K)+b*hz.toInteger)) = 1 at u
  rw [map_add,map_mul,map_intCast,map_intCast] at u
  exact u

omit hp [IsCMField K] [IsCyclotomicExtension {p} ℚ K] in
theorem unequal (hq : q≠0) (root : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z))
    (P : HeightOneSpectrum (𝓞 K)) (support : count K P (I:FI K)≠0) :
    WithZero.log (P.valuation K (X a b z))≠0 := by
  have hx : X a b z ≠ 0 := by
    apply (spanSingleton_ne_zero_iff (S:=(𝓞 K)⁰)).mp
    rw [←root]
    exact pow_ne_zero _ (Units.ne_zero I)
  have e := congrArg (count K P) root
  rw [count_pow,VariableQuotient.principal_count P hx] at e
  intro zero
  rw [zero,neg_zero] at e
  exact mul_ne_zero (Int.natCast_ne_zero.mpr hq) support e

theorem support (hq : q≠0) (hz : IsPrimitiveRoot z p)
    (root : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z))
    (P : HeightOneSpectrum (𝓞 K)) (live : count K P (I:FI K)≠0) :
    (p:𝓞 K) ∉ P.asIdeal ∧
      ((a:𝓞 K)+b*hz.toInteger ∈ P.asIdeal ∨ (b:𝓞 K)+a*hz.toInteger ∈ P.asIdeal) := by
  have bad := unequal hq root P live
  constructor
  · intro above
    have e := VariableQuotient.fixed_valuation P (VariableQuotient.stable hz P above)
      (X a b z)
    rw [X,VariableQuotient.conjugate_ratio hz,map_inv₀] at e
    have v := congrArg WithZero.log e
    rw [WithZero.log_inv] at v
    apply bad
    unfold X
    omega
  · by_contra! none
    apply bad
    rw [X,map_div₀,linear_unit hz P none.1,linear_unit hz P none.2,_root_.div_one,WithZero.log_one]

#print axioms linear_unit
#print axioms unequal
#print axioms support
end
end Proofs.Beal.VariableOrbitJacobiSupport
