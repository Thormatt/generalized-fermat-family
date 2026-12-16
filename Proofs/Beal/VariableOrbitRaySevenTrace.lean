module

public import Proofs.Beal.VariableOrbitRayWildAxis
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic

/-! # Seventh-root moments over a cubic residue field

The two order-three Frobenius classes give the same trace G of the
basic ray. The extra factor delta^(q−1) on the axis changes this
trace to 3G in class 2 and 4G in class 4. Here G^2 = −7.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySevenTrace
open VariableOrbitRayWildAxis Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {K : Type*} [Field K] {w : K}

def G (w : K) := -((1-w)*(1-w^2)*(1-w^4))
def D (w : K) := w-w⁻¹

theorem primitive₂ (hw : IsPrimitiveRoot w 7) : IsPrimitiveRoot (w^2) 7 :=
  hw.pow_of_coprime 2 (by decide)

theorem primitive₄ (hw : IsPrimitiveRoot w 7) : IsPrimitiveRoot (w^4) 7 :=
  hw.pow_of_coprime 4 (by decide)

theorem nonzero (hw : IsPrimitiveRoot w 7) : G w ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (hw.ne_one (by decide)).symm)
    (sub_ne_zero.mpr ((primitive₂ hw).ne_one (by decide)).symm))
    (sub_ne_zero.mpr ((primitive₄ hw).ne_one (by decide)).symm))

private theorem relation (hw : IsPrimitiveRoot w 7) :
    1+w+w^2+w^3+w^4+w^5+w^6=0 := by
  have h := (mul_eq_zero.mp ((mul_geom_sum w 7).trans
    (sub_eq_zero.mpr hw.pow_eq_one))).resolve_left (sub_ne_zero.mpr (hw.ne_one (by decide)))
  simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] using h

theorem square (hw : IsPrimitiveRoot w 7) : G w^2 = -7 := by
  unfold G
  linear_combination (8-10*w+w^2+5*w^3-7*w^4+5*w^5+w^6-3*w^7+w^8)*relation hw

theorem ray_sum (hw : IsPrimitiveRoot w 7) : ray w+ray (w^2)+ray (w^4) = G w := by
  have h1 := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have h2 := sub_ne_zero.mpr ((primitive₂ hw).ne_one (by decide)).symm
  have h4 := sub_ne_zero.mpr ((primitive₄ hw).ne_one (by decide)).symm
  apply mul_right_cancel₀ (neg_ne_zero.mpr (nonzero hw))
  calc
    _ = (1+w)*(1-w^2)*(1-w^4)+(1-w)*(1+w^2)*(1-w^4)+(1-w)*(1-w^2)*(1+w^4) := by
      unfold G ray
      field_simp
    _ = 7 := by linear_combination 3*hw.pow_eq_one - relation hw
    _ = G w * -G w := by rw [mul_neg,←sq,square hw,neg_neg]

theorem odd_sum (hw : IsPrimitiveRoot w 7) : D w+D (w^2)+D (w^4) = G w := by
  have h1 : w^6=w⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ,hw.pow_eq_one])
  have h2 : w^5=(w^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_add];exact hw.pow_eq_one)
  have h4 : w^3=(w^4)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_add];exact hw.pow_eq_one)
  rw [D,D,D,←h1,←h2,←h4,G]
  linear_combination -hw.pow_eq_one

theorem eight (hw : IsPrimitiveRoot w 7) : (w^4)^2=w := by
  rw [←pow_mul,show 4*2=7+1 by decide,pow_succ,hw.pow_eq_one,one_mul]

private theorem factor₂ (hw : IsPrimitiveRoot w 7) :
    delta (w^2)/delta w*ray w = 4*ray w-D w := by
  have n := hw.ne_zero (by decide)
  have e := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have d : delta w = -(1-w)^2/w := by rw [delta];field_simp;ring
  rw [d,delta,D,ray]
  field_simp
  ring

private theorem factor₄ (hw : IsPrimitiveRoot w 7) :
    delta (w^4)/delta w*ray w = 9*ray w-D (w^2)-4*D w := by
  have n := hw.ne_zero (by decide)
  have e := sub_ne_zero.mpr (hw.ne_one (by decide)).symm
  have d : delta w = -(1-w)^2/w := by rw [delta];field_simp;ring
  have h : w^4=(w^3)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_add];exact hw.pow_eq_one)
  rw [d,h,delta,D,D,ray]
  field_simp
  ring

variable {q : ℕ} [hq : Fact q.Prime] [CharP K q]

theorem axis₂ (hw : IsPrimitiveRoot w 7) (h : q%7=2) :
    delta w^(q-1)*ray w=4*ray w-D w := by
  have e : w^q=w^2 := by rw [pow_eq_pow_mod q hw.pow_eq_one,h]
  rw [←factor₂ hw,←e,←show delta w^q=delta (w^q) from map_delta (frobenius K q) w]
  rw [pow_sub₀ _ (delta_unit hw (by decide)) hq.out.one_le,pow_one,div_eq_mul_inv]

theorem axis₄ (hw : IsPrimitiveRoot w 7) (h : q%7=4) :
    delta w^(q-1)*ray w=9*ray w-D (w^2)-4*D w := by
  have e : w^q=w^4 := by rw [pow_eq_pow_mod q hw.pow_eq_one,h]
  rw [←factor₄ hw,←e,←show delta w^q=delta (w^q) from map_delta (frobenius K q) w]
  rw [pow_sub₀ _ (delta_unit hw (by decide)) hq.out.one_le,pow_one,div_eq_mul_inv]

variable [Finite K] [Algebra (ZMod q) K]

omit [CharP K q] in
theorem cubic (deg : Module.finrank (ZMod q) K=3)
    (h : q%7=2 ∨ q%7=4) (hw : IsPrimitiveRoot w 7)
    (f : K → K) (comm : ∀ a, (f a)^q=f (a^q)) :
    algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (f w))=f w+f (w^2)+f (w^4) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,deg,Nat.card_zmod]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,sq q,pow_mul (f w),comm]
  rcases h with h|h
  · have e : w^q=w^2 := by rw [pow_eq_pow_mod q hw.pow_eq_one,h]
    rw [e,pow_right_comm w 2 q,e,←pow_mul]
  · have e : w^q=w^4 := by rw [pow_eq_pow_mod q hw.pow_eq_one,h]
    rw [e,pow_right_comm w 4 q,e,←pow_mul]
    have e16 : w^(4*4) = w^2 := pow_eq_pow_of_modEq (by decide : 4*4 ≡ 2 [MOD 7]) hw.pow_eq_one
    rw [e16,add_right_comm]

theorem basic (deg : Module.finrank (ZMod q) K=3)
    (h : q%7=2 ∨ q%7=4) (hw : IsPrimitiveRoot w 7) :
    algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (ray w)) = G w := by
  rw [cubic deg h hw ray (map_ray (frobenius K q)),ray_sum hw]

theorem axis (deg : Module.finrank (ZMod q) K=3)
    (h : q%7=2 ∨ q%7=4) (hw : IsPrimitiveRoot w 7) :
    algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (delta w^(q-1)*ray w)) =
      (if q%7=2 then 3 else 4)*G w := by
  have comm (a : K) : (delta a^(q-1)*ray a)^q=delta (a^q)^(q-1)*ray (a^q) := by
    change frobenius K q _=_
    rw [map_mul,map_pow,map_delta,map_ray]
    rfl
  rw [cubic deg h hw (fun a => delta a^(q-1)*ray a) comm]
  rcases h with h|h
  · rw [ite_eq_left h,axis₂ hw h,axis₂ (primitive₂ hw) h,axis₂ (primitive₄ hw) h]
    linear_combination 4*ray_sum hw-odd_sum hw
  · rw [ite_eq_right (show q%7≠2 by omega),axis₄ hw h,axis₄ (primitive₂ hw) h,
      axis₄ (primitive₄ hw) h,eight hw,←pow_mul w 2 2]
    linear_combination 9*ray_sum hw-5*odd_sum hw

#print axioms square
#print axioms basic
#print axioms axis
end
end Proofs.Beal.VariableOrbitRaySevenTrace
