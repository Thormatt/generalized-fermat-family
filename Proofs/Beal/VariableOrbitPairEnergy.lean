module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # Product and ratio energies in a finite commutative group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairEnergy
noncomputable section

open Finset
variable {G : Type*} [CommGroup G] [Fintype G]
set_option maxHeartbeats 1000000

def prod (f : G → ℝ) (x : G) : ℝ := ∑ y, f y * f (x/y)

def ratio (f : G → ℝ) (x : G) : ℝ := ∑ y, f y * f (x*y)

theorem sum_prod (f : G → ℝ) : (∑ x, prod f x) = (∑ x, f x)^2 := by
  rw [sq,sum_mul_sum]
  unfold prod
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact Fintype.sum_equiv (Equiv.divRight y) _ _ (fun _ => rfl)

theorem sum_ratio (f : G → ℝ) : (∑ x, ratio f x) = (∑ x, f x)^2 := by
  rw [sq,sum_mul_sum]
  unfold ratio
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun _ => rfl)

/-- For two products with value x and first factors y and z, the ratio y/z
also carries x/y to x/z. -/
theorem energy (f : G → ℝ) : (∑ x, prod f x ^ 2) = ∑ x, ratio f x ^ 2 := by
  let e : G × G × G ≃ G × G × G :=
    { toFun := fun (x,y,z) => (y/z,z,x/y)
      invFun := fun (u,v,w) => (w*(u*v),u*v,v)
      left_inv := by rintro ⟨x,y,z⟩; simp
      right_inv := by rintro ⟨u,v,w⟩; simp }
  let h (x : G × G × G) := (f x.2.1 * f (x.1 / x.2.1)) * (f x.2.2 * f (x.1 / x.2.2))
  let k (x : G × G × G) := (f x.2.1 * f (x.1 * x.2.1)) * (f x.2.2 * f (x.1 * x.2.2))
  have eq : (∑ x, h x) = ∑ x, k x := by
    apply Fintype.sum_equiv e
    rintro ⟨x,y,z⟩
    change _ = k (y/z,z,x/y)
    simp only [h,k,div_mul_cancel]
    rw [mul_comm (y/z),div_mul_div_cancel]
    ring
  simpa only [Fintype.sum_prod_type,h,k,sq,prod,ratio,sum_mul_sum] using eq

theorem variance (f : G → ℝ) (m : ℝ) :
    (∑ x, (prod f x - m)^2) = ∑ x, (ratio f x - m)^2 := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    sum_prod,sum_ratio,energy]

def center (f : G → ℝ) (x : G) : ℝ := f x - (∑ y, f y) / Fintype.card G

theorem sum_center (f : G → ℝ) : ∑ x, center f x = 0 := by
  have n : (Fintype.card G:ℝ) ≠ 0 := by positivity
  simp only [center,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ n,sub_self]

theorem shift (f : G → ℝ) (x : G) :
    prod (center f) x = prod f x - (∑ y, f y)^2 / Fintype.card G := by
  have n : (Fintype.card G:ℝ) ≠ 0 := by positivity
  have eq : (∑ y, f (x/y)) = ∑ y, f y := (Equiv.divLeft x).sum_comp f
  let m := (∑ y, f y) / Fintype.card G
  have row (y : G) :
      center f y * center f (x/y) = f y * f (x/y) - f y * m - m * f (x/y) + m^2 := by
    change (f y-m)*(f (x/y)-m) = _
    ring
  simp only [prod,row,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,eq,
    sum_const,card_univ,nsmul_eq_mul]
  unfold m
  field_simp
  ring

theorem centered_le (f : G → ℝ) (m : ℝ) :
    (∑ x, ratio (center f) x ^ 2) ≤ ∑ x, (prod f x - m)^2 := by
  let d := (∑ y, f y)^2 / Fintype.card G - m
  have row (x : G) : (prod f x - m)^2 =
      prod (center f) x ^ 2 + prod (center f) x * (2*d) + d^2 := by
    rw [shift]
    unfold d
    ring
  rw [←energy]
  simp only [row,sum_add_distrib,←sum_mul,sum_prod,sum_center,zero_pow (by decide : 2≠0),
    zero_mul,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

#print axioms energy
#print axioms variance
#print axioms centered_le

end
end Proofs.Beal.VariableOrbitPairEnergy
