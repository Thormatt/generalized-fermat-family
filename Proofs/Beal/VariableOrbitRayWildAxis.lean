module

public import Proofs.Beal.VariableSplitWitt
import Mathlib.Tactic

/-! # The axis tangent over arbitrary residue fields

Keep the q-th power on the tame abscissa. For higher residue degree
the first moment acquires the factor delta^(q−1). The successive
moments still form a geometric progression of ratio ray^2.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayWildAxis
open VariableCusp (axisTarget residue_two_ne)
open VariableWittDisk (value)
open VariableSplitSamples (transport)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {K : Type*} [Field K] {p q : ℕ} {w : K}

def ray (w : K) := (1+w)/(1-w)
def delta (w : K) := 2-(w+w⁻¹)

theorem map_ray {L : Type*} [Field L] (f : K →+* L) (w : K) : f (ray w)=ray (f w) := by
  rw [ray,ray,map_div₀,map_add,map_sub,map_one]

theorem map_delta {L : Type*} [Field L] (f : K →+* L) (w : K) :
    f (delta w)=delta (f w) := by
  rw [delta,delta,map_sub,map_add,map_inv₀,map_ofNat]

theorem delta_unit (hw : IsPrimitiveRoot w p) (hp : 1<p) : delta w≠0 := by
  have h := hw.ne_zero (show p≠0 by omega)
  have e : delta w = -(1-w)^2/w := by rw [delta];field_simp;ring
  rw [e]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr
    (hw.ne_one hp).symm))) h

theorem ratio (hw : IsPrimitiveRoot w p) (hp : 1<p) :
    delta w * ray w^2 = delta w - 4 := by
  have n := hw.ne_zero (show p≠0 by omega)
  have d := sub_ne_zero.mpr (hw.ne_one hp).symm
  rw [delta,ray]
  field_simp
  ring

theorem half (odd : Odd q) : 2*(q/2)+1=q := by obtain ⟨n,e⟩ := odd;omega

variable [hq : Fact q.Prime] [CharP K q]

theorem two (odd : Odd q) : (2:K) ≠ 0 := residue_two_ne (half odd)

omit hq [CharP K q] in
theorem square (odd : Odd q) (p : ℕ) (w : K) :
    value p q .axis w ^2 = delta w^q*delta w/4*ray w^2 := by
  change ((delta w)^((q-1)/2+1)/2*ray w)^2=_
  rw [mul_pow,div_pow,←pow_mul,
    show ((q-1)/2+1)*2=q+1 by have := half odd;omega,
    pow_succ (delta w) q,show (2:K)^2=4 by ring]

theorem displacement (odd : Odd q) (hw : IsPrimitiveRoot w p) (hp : 1<p) :
    delta (w^q) - (-(value p q .axis w)^2)=delta w^q*delta w/4 := by
  have pow : delta (w^q) = delta w^q := (map_delta (frobenius K q) w).symm
  rw [square odd,pow]
  have h : (4:K)≠0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ (two odd)
  field_simp
  linear_combination delta w^q * ratio hw hp

theorem start (odd : Odd q) (hw : IsPrimitiveRoot w p) (hp : 1<p) :
    value p q .axis w * ((delta w^q*delta w/4)^(q/2-1)/delta (w^q)^(q/2-1)) =
      2*delta w^(q-1)*ray w := by
  have hg := half odd
  have pos := hq.out.two_le
  have d := delta_unit hw hp
  have t : (2:K)≠0 := two odd
  have u : (4:K)^(q/2-1)*4=1 := by
    rw [←pow_succ,Nat.sub_add_cancel (show 1≤q/2 by omega),show (4:K)=2^2 by ring,
      ←pow_mul,show 2*(q/2)=q-1 by omega]
    apply mul_right_cancel₀ t
    rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le,←frobenius_def,map_ofNat,one_mul]
  have eq : delta w^q*delta w/4/delta (w^q) = delta w/4 := by
    rw [show delta (w^q) = delta w^q from (map_delta (frobenius K q) w).symm]
    field_simp
  rw [←div_pow,eq,div_pow]
  change delta w^((q-1)/2+1)/2 * ray w * _=_
  calc
    _ = (delta w ^ ((q-1)/2+1+(q/2-1))) * ray w / (2*4^(q/2-1)) := by
      rw [pow_add];ring
    _ = _ := by
      rw [show (q-1)/2+1+(q/2-1)=q-1 by omega,
        div_eq_iff (mul_ne_zero t (left_ne_zero_of_mul (u ▸ one_ne_zero)))]
      linear_combination -delta w^(q-1)*ray w*u

theorem formula (odd : Odd q) (hw : IsPrimitiveRoot w p) (hp : 1<p)
    (j : ℕ) (hj : j<q/2) :
    transport (value p q .axis w)
      (axisTarget (q/2) (delta (w^q)) (-(value p q .axis w)^2)) j =
      2*delta w^(q-1)*ray w * (ray w^2)^j := by
  rw [transport,axisTarget,displacement odd hw hp,pow_succ,pow_mul,square odd,mul_pow,
    ←start odd hw hp]
  apply Eq.symm
  rw [show q/2-1=j+(q/2-j-1) by omega,pow_add]
  ring

#print axioms displacement
#print axioms start
#print axioms formula
end
end Proofs.Beal.VariableOrbitRayWildAxis
