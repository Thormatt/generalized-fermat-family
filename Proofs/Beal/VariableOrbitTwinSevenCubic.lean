module

public import Proofs.Beal.VariableOrbitTwinSevenRow
import Mathlib.Tactic

/-! # Both nonreal cubic values force the same pair of congruences

Frobenius exchanges the nonidentity cube roots. A single inequality
A + C ≠ 0 excludes both in A + B t − C t².
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenCubic
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

open VariableOrbitTwinSevenRow (o113)
open scoped VariableOrbitTwinSevenRow
local notation "Q" => ZMod 113
variable {K : Type*} [Field K] [CharP K 113]
local notation "ι" => ZMod.castHom (dvd_refl 113) K

theorem force {x : K} (cube : x^3 = 1) {a b c : Q}
    (e : ι a + ι b*x - ι c*x^2 = 0) (nz : a+c ≠ 0) :
    x = 1 ∧ a+b-c = 0 := by
  have eq : x = 1 := by
    by_contra nx
    have ne : x^2 ≠ x := by
      have n0 : x ≠ 0 := by
        intro h
        rw [h,zero_pow (by decide)] at cube
        exact zero_ne_one cube
      exact fun h => nx (mul_left_cancel₀ n0 (by rw [←sq,h,mul_one]))
    have fx : frobenius K 113 x=x^2 := by
      rw [frobenius_def,show 113=3*37+2 by decide,pow_add,pow_mul,cube,one_pow,one_mul]
    have fc (y : Q) : frobenius K 113 (ι y)=ι y := by
      rw [frobenius_def,←map_pow,ZMod.pow_card]
    have ee := congrArg (frobenius K 113) e
    rw [map_sub,map_add,map_mul,map_mul,map_pow,fc,fc,fc,fx,map_zero,
      ←pow_mul,show 2*2=3+1 by decide,pow_succ x 3,cube,one_mul] at ee
    have cancel : ι b + ι c = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
      linear_combination ee - e
    have cyc : x^2+x+1=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr nx)
      linear_combination cube
    apply nz
    apply (ι).injective
    rw [map_add,map_zero]
    linear_combination e - x * cancel + (ι c) * cyc
  refine ⟨eq,(ι).injective ?_⟩
  rw [map_sub,map_add,map_zero]
  simpa only [eq,one_pow,mul_one] using e

theorem base {x : K} (cube : x^3=1) (zero : -5-3*x+x^2=0) : False := by
  have eq : ι (-5) + ι (-3)*x - ι (-1)*x^2 = 0 := by
    rw [map_neg,map_ofNat,map_neg,map_ofNat,map_neg,map_one]
    linear_combination zero
  exact (by decide +kernel : (-5:Q) + -3 - -1 ≠ 0) (force cube eq (by decide +kernel)).2

#print axioms force
#print axioms base

end
end Proofs.Beal.VariableOrbitTwinSevenCubic
