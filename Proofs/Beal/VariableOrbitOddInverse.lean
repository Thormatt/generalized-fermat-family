module

public import Proofs.Beal.VariableOrbitOddHomogeneous
import Mathlib.Tactic

/-! # Compare the two homogeneous orientations at inverse arguments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddInverse
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitOddHomogeneous (form mixed diff)
open VariableOrbitOddSlopeDegree (part)
variable {R : Type*} [Field R]

theorem scale (q : ℕ) (a b A B t : R) (nt : t ≠ 0) :
    form q a b A B t 1 = t^q * form q a b A B 1 t⁻¹ := by
  have h : mixed q a b t 1 = t^q * mixed q a b 1 t⁻¹ := by
    rw [mixed,mixed,mul_sum]
    apply sum_congr rfl
    intro i hi
    have e : t^q * (t⁻¹)^i = t^(q-i) := by
      rw [inv_pow,←div_eq_mul_inv,div_eq_iff (pow_ne_zero i nt),←pow_add,
        Nat.sub_add_cancel (mem_Ico.mp hi).2.le]
    simp only [mul_one,mul_pow]
    rw [←e]
    ring
  rw [form,form,h,one_pow,inv_pow]
  have e := mul_inv_cancel₀ (pow_ne_zero q nt)
  linear_combination -B*e

theorem inverse (q : ℕ) (a b A B t : R) (nt : t ≠ 0) :
    form q a b A B t 1 / (b+a*t^q) = form q a b A B 1 t⁻¹ / (a+b*(t⁻¹)^q) := by
  rw [scale _ _ _ _ _ t nt]
  have e : b+a*t^q=t^q*(a+b*(t⁻¹)^q) := by
    rw [inv_pow]
    linear_combination -b*(mul_inv_cancel₀ (pow_ne_zero q nt))
  rw [e,mul_div_mul_left _ _ (pow_ne_zero q nt)]

theorem values (q : ℕ) (a b A B : ℤ) (t : R) :
    aeval t (diff q a b A B) =
      form q (a:R) b A B 1 t * (b+a*t^q) - form q (a:R) b A B t 1 * (a+b*t^q) := by
  simp only [diff,form,mixed,map_sub,map_mul,map_add,map_sum,map_pow,aeval_C,aeval_X,map_one,
    map_natCast,algebraMap_int_eq,Int.coe_castRingHom]

theorem value (q : ℕ) (a b : ℤ) (t : R) :
    aeval t (part q a b) = ((a:R)+b*t)^q * (b+a*t^q) := by
  simp only [part,map_mul,map_add,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]

#print axioms scale
#print axioms inverse
#print axioms values
#print axioms value

end
end Proofs.Beal.VariableOrbitOddInverse
