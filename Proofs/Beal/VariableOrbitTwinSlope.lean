module

public import Proofs.Beal.VariableOrbitTwinPoles
import Mathlib.Tactic

/-! # Two independent tangent columns in the split residue field

The slope between the two translations is z + z⁻¹. It differs at the
places indexed by 1 and 2. No root order condition on q modulo p is
needed for this two-row calculation.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSlope
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRankProduct (r invert)
open VariableOrbitTwinPoles (V labels)
variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem value (big : 7 ≤ p) : V false z = 2*z/(1-z^2) := by
  have e₁ := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt).symm
  have e₂ : 1-z^2 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm
  change r z - r (z^2) = _
  unfold r
  field_simp
  ring

theorem first (big : 7 ≤ p) (two : (2:K) ≠ 0) : V false z ≠ 0 := by
  rw [value hz big]
  exact div_ne_zero (mul_ne_zero two (hz.ne_zero hp.out.ne_zero))
    (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm)

theorem ratio (big : 7 ≤ p) : V true z = (z+z⁻¹)*V false z := by
  have nz := hz.ne_zero hp.out.ne_zero
  have e₂ : 1-z^2 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm
  rw [value hz big]
  change r (z^2) - r ((z^2)⁻¹) = _
  rw [invert _ (pow_ne_zero _ nz)]
  unfold r
  field_simp
  ring

theorem second (big : 7 ≤ p) (two : (2:K) ≠ 0) : V true z ≠ 0 := by
  rw [ratio hz big]
  refine mul_ne_zero ?_ (first hz big two)
  intro e
  apply VariableOrbitTwinPoles.denom hz big
  have nz := hz.ne_zero hp.out.ne_zero
  rw [show 1+z^2=(z+z⁻¹)*z by field_simp; ring,e,zero_mul]

theorem separate (big : 7 ≤ p) : z^2+(z^2)⁻¹ ≠ z+z⁻¹ := by
  have nz := hz.ne_zero hp.out.ne_zero
  have e₁ := sub_ne_zero.mpr (hz.ne_one hp.out.one_lt)
  have e₃ : z^3-1 ≠ 0 :=
    sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (by decide) (by omega))
  intro e
  apply mul_ne_zero e₁ e₃
  rw [show (z-1)*(z^3-1)=(z^2+(z^2)⁻¹-(z+z⁻¹))*z^2 by field_simp; ring,
    e,sub_self,zero_mul]

theorem det (big : 7 ≤ p) (two : (2:K) ≠ 0) :
    V false z * V true (z^2) - V true z * V false (z^2) ≠ 0 := by
  have hz' : IsPrimitiveRoot (z^2) p := (labels hz big false).2.1
  rw [ratio hz big,ratio hz' big]
  convert! mul_ne_zero (sub_ne_zero.mpr (separate hz big))
    (mul_ne_zero (first hz big two) (first hz' big two)) using 1
  ring

#print axioms ratio
#print axioms separate
#print axioms det

end
end Proofs.Beal.VariableOrbitTwinSlope
