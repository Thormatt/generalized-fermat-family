module

public import Proofs.Beal.VariableOrbitTwinSlope
import Mathlib.Tactic

/-! # A common real parameter and its cyclotomic factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinCross
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRankProduct (r)
open VariableOrbitTwinPoles (C j k l denom)
variable {K F : Type*} [Field K] [Field F]

theorem map_C (f : K →+* F) (x : K) : f (C x) = C (f x) := by
  simp [C]

variable {p : ℕ} [hp : Fact p.Prime] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem C_inv (big : 7 ≤ p) : C (z⁻¹) = C z := by
  have nz := hz.ne_zero hp.out.ne_zero
  have d := denom hz big
  have e := denom hz.inv big
  unfold C
  rw [div_eq_div_iff e d]
  field_simp
  ring

theorem ne (big : 7 ≤ p) : C z ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (hz.ne_zero hp.out.ne_zero)) (denom hz big)

theorem factors (big : 7 ≤ p) :
    C z = -z*(1-z^2)/(1-z^4) ∧
    1-C z = (1-z^3)*(1-z^2)/((1-z)*(1-z^4)) ∧
    2*C z-1 = -(1+z)^2/(1+z^2) := by
  have e₁ := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm
  have e₄ : 1-z^4 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm
  have d := denom hz big
  unfold C
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem complement (big : 7 ≤ p) : 1-C z ≠ 0 := by
  have e (i : ℕ) (pos : 0 < i) (lt : i < p) : 1-z^i ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by omega) lt).symm
  rw [(factors hz big).2.1]
  exact div_ne_zero (mul_ne_zero (e 3 (by decide) (by omega)) (e 2 (by decide) (by omega)))
    (mul_ne_zero (sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm) (e 4 (by decide) (by omega)))

theorem unit (big : 7 ≤ p) : 2*C z-1 ≠ 0 := by
  have plus : 1+z ≠ 0 := by
    intro h
    apply (show z^2 ≠ 1 from hz.pow_ne_one_of_pos_of_lt (by decide) (by omega))
    linear_combination (z-1)*h
  rw [(factors hz big).2.2]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ plus)) (denom hz big)

theorem ratio (big : 7 ≤ p) (two : (2:K) ≠ 0) (o : Bool) :
    (r (l o z) - r (k o z))/(r (j o z) - r (k o z)) = C z := by
  have v : r (j o z) - r (k o z) ≠ 0 := by
    cases o
    · exact VariableOrbitTwinSlope.first hz big two
    · exact VariableOrbitTwinSlope.second hz big two
  rw [div_eq_iff v,VariableOrbitTwinPoles.affine hz big]
  ring

#print axioms map_C
#print axioms C_inv
#print axioms ne
#print axioms factors
#print axioms complement
#print axioms unit
#print axioms ratio

end
end Proofs.Beal.VariableOrbitTwinCross
