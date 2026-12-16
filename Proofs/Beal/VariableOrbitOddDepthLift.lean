module

public import Proofs.Beal.VariableOrbitOddDepthReflect
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Lifting congruences by powers in a commutative ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDepthLift
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

open NumberField

section General
variable {R : Type*} [CommRing R] {x y : R}

/-- The divided difference of the qth power agrees with q times a power
modulo x−y. -/
theorem divided (q : ℕ) (h : (q:R) ∣ x-y) :
    (q:R) ∣ ∑ i ∈ range q, x^i*y^(q-1-i) := by
  have e : (q:R) ∣ (∑ i ∈ range q, x^i*y^(q-1-i)) - (q:R)*y^(q-1) := by
    rw [←geom_sum₂_self y q,←sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [←sub_mul]
    exact dvd_mul_of_dvd_left (h.trans (sub_dvd_pow_sub_pow _ _ _)) _
  simpa only [sub_add_cancel] using dvd_add e (dvd_mul_right (q:R) (y^(q-1)))

/-- The same argument works even for composite exponents and zero divisors. -/
theorem power (q m : ℕ) (h : (q:R) ∣ x-y) :
    (q:R)^(m+1) ∣ x^(q^m)-y^(q^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have eq := h.trans (sub_dvd_pow_sub_pow x y (q^m))
    rw [pow_succ' (q:R),pow_succ q,pow_mul,pow_mul y,←geom_sum₂_mul]
    exact mul_dvd_mul (divided q eq) ih

end General

theorem lift {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    (ne : p ≠ q) (m : ℕ) {x y : 𝓞 K} (h : (q:𝓞 K) ∣ x^(q^m)-y^(q^m)) :
    (q:𝓞 K)^(m+1) ∣ x^(q^m)-y^(q^m) :=
  power q m (VariableOrbitOddDepthReflect.reflect hz ne m h)

#print axioms power
#print axioms lift

end
end Proofs.Beal.VariableOrbitOddDepthLift
