module

public import Proofs.Beal.VariableClassAction
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Transport of the cyclotomic quotient and its root ideal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayQuotientAction
open NumberField FractionalIdeal
open VariableQuotient (FI j)
open VariableClassAction (ideal)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] {p q : ℕ} {a b c : ℤ} {z : K}

abbrev X (a b : ℤ) (z : K) : K := ((a:K)+b*z)/((b:K)+a*z)

theorem map_X (σ : K ≃+* K) (a b : ℤ) (z : K) : σ (X a b z) = X a b (σ z) := by
  simp only [X,map_div₀,map_add,map_mul,map_intCast]

variable [NumberField K]

theorem nonzero (hpo : Odd p) (hz : IsPrimitiveRoot z p)
    (he : a^p+b^p=c^q) (hc : c≠0) : X a b z ≠ 0 :=
  div_ne_zero (VariableQuotient.linear_ne hpo hz he hc)
    (VariableQuotient.linear_ne hpo hz ((add_comm _ _).trans he) hc)

theorem conjugate [IsCMField K] [NeZero p] (hz : IsPrimitiveRoot z p)
    (σ : K ≃+* K) (a b : ℤ) (d : ℕ) :
    j K (X a b (σ z) / (X a b z)^d) = (X a b (σ z) / (X a b z)^d)⁻¹ := by
  rw [map_div₀,map_pow,show j K (X a b (σ z)) = (X a b (σ z))⁻¹ from
      VariableQuotient.conjugate_ratio (hz.map_of_injective σ.injective) a b,
    show j K (X a b z) = (X a b z)⁻¹ from VariableQuotient.conjugate_ratio hz a b,
    inv_pow,inv_div_inv,inv_div]

/-- Extending the integral automorphism back to the fraction field recovers σ. -/
theorem induced (σ : K ≃+* K) (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (K:=K) (L:=K)
      (RingOfIntegers.mapRingEquiv σ) x = σ x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  rw [map_div₀,map_div₀,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

variable {I : (FI K)ˣ} {x : K} (σ : K ≃+* K)
    (root : (I:FI K)^q = spanSingleton (𝓞 K)⁰ x)
include root

theorem transport : (ideal K σ I:FI K)^q = spanSingleton (𝓞 K)⁰ (σ x) := by
  change (ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv σ) (I:FI K))^q = _
  rw [←map_pow,root,ringEquivOfRingEquiv_spanSingleton,induced]

theorem difference (d : ℕ) :
    (↑(ideal K σ I / I^d):FI K)^q = spanSingleton (𝓞 K)⁰ (σ x / x^d) := by
  rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,div_pow,pow_right_comm _ d q,
    transport σ root,root,map_div₀,map_pow]

#print axioms nonzero
#print axioms conjugate
#print axioms transport
#print axioms difference
end
end Proofs.Beal.VariableOrbitRayQuotientAction
