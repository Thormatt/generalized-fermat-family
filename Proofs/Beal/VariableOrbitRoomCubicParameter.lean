module

public import Proofs.Beal.VariableOrbitRoomCubicPair
import Mathlib.Tactic

/-! # The inverse square root through order three without dividing by the displacement -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicParameter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)
    (unit : ∀ r, π r ≠ 0 → IsUnit r) (two : (2:K) ≠ 0)
    {t l s d a b c h : R}
include unit two

theorem expansion (z : π s = 0) (n : π l ≠ 0) (r : π t=π l)
    (eq : t^2*(1+s) = l^2) :
    ∃ u : R, 8*t = l*(8-4*s+3*s^2) + s^3*u ∧ 2*π u = -5*π l := by
  let P := l*(8-4*s+3*s^2)
  let T := (8*t+P)*(1+s)
  have nz : (16:K) ≠ 0 := by
    rw [show (16:K) = 2^4 by norm_num]
    exact pow_ne_zero _ two
  have rt : π T = 16*π l := by
    simp only [T,P,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,r,z]
    ring
  have it := unit T (by rw [rt];exact mul_ne_zero nz n)
  have e : (8*t-P)*T = s^3 * (-l^2*(40-15*s+9*s^2)) := by
    unfold T P
    linear_combination 64*eq
  obtain ⟨u,hu⟩ := (it.dvd : T ∣ -l^2*(40-15*s+9*s^2))
  have a' : 8*t-P = s^3*u := it.mul_right_cancel (by rw [e,hu];ring)
  refine ⟨u,by change 8*t=P+_;linear_combination a',?_⟩
  have f := congrArg π hu
  simp only [map_neg,map_mul,map_pow,map_add,map_sub,map_ofNat,z,rt] at f
  have n8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by norm_num];exact pow_ne_zero _ two
  apply mul_left_cancel₀ (mul_ne_zero n8 n)
  linear_combination -f

theorem parameter (hd : π d=0) (n : π l ≠ 0) (r : π t=π l)
    (eq : t^2*(1+(d*a+d^2*b+d^3*c)) = l^2) (ih : 8*h=1) :
    ∃ u : R, t = l + d*(-4*h*l*a) + d^2*(h*l*(3*a^2-4*b)) + d^3*u ∧
      16*π u = π l*(-8*π c+12*π a*π b-5*π a^3) := by
  let s := d*a+d^2*b+d^3*c
  have z : π s=0 := by simp [s,hd]
  obtain ⟨w,hw,rw'⟩ := expansion π unit two z n r eq
  let x := a+d*b+d^2*c
  let y := b+d*c
  let u := h*(l*(-4*c+3*y*(x+a))+x^3*w)
  have sq : s^2=d^2*a^2+d^3*y*(x+a) := by unfold s x y;ring
  have cu : s^3=d^3*x^3 := by rw [show s=d*x by unfold s x;ring,mul_pow]
  refine ⟨u,?_,?_⟩
  · rw [sq,cu] at hw
    unfold s at hw
    unfold u
    linear_combination h*hw + (l-t)*ih
  have rh := congrArg π ih
  rw [map_mul,map_ofNat,map_one] at rh
  have rx : π x = π a := by simp [x,hd]
  have ry : π y = π b := by simp [y,hd]
  simp only [u,map_mul,map_add,map_pow,map_neg,map_ofNat,rx,ry]
  linear_combination (2*π l*(-4*π c+6*π a*π b)+2*π a^3*π w)*rh + π a^3*rw'

#print axioms expansion
#print axioms parameter

end
end Proofs.Beal.VariableOrbitRoomCubicParameter
