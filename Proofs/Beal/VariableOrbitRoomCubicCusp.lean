module

public import Proofs.Beal.VariableOrbitRoomCubicPair
public import Proofs.Beal.VariableOrbitRoomCubicParameter
import Mathlib.Tactic

/-! # Cubic expansion at a common nonzero cusp -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicCusp
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomCubicPair (Pair)
open VariableOrbitRoomCubicParameter (parameter)

variable {R K : Type*} [CommRing R] [Field K] (π : R →+* K)

def first (h l J : R) := -4*h*l*J
def middle (h l J : K) := h*l*(3*J^2-2*J)
def last (l J : K) := l*(-4*J+18*J^2-15*J^3)/48

variable (unit : ∀ r, π r ≠ 0 → IsUnit r) (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    {t l d a b c h J w v t' : R}
include unit two three

theorem single (hd : π d=0) (n : π l ≠ 0) (r : π t=π l)
    (eq : t^2*(1+J*((1+d*a+d^2*b+d^3*c)-1)) = l^2) (ih : 8*h=1)
    (rb : π b=(π a)^2/2) (rc : π c=(π a)^3/6) :
    ∃ u : R, t = l + d*(first h l J*a) + d^2*(h*l*(3*(J*a)^2-4*(J*b))) + d^3*u ∧
      π u = last (π l) (π J) * (π a)^3 := by
  rw [show J*((1+d*a+d^2*b+d^3*c)-1)=d*(J*a)+d^2*(J*b)+d^3*(J*c) by ring] at eq
  obtain ⟨u,hu,ru⟩ := parameter π unit two hd n r eq ih
  refine ⟨u,?_,?_⟩
  · rw [hu,first];ring
  · simp only [map_mul,rb,rc] at ru
    have n16 : (16:K)≠0 := by rw [show (16:K)=2^4 by norm_num];exact pow_ne_zero _ two
    apply mul_left_cancel₀ n16
    rw [ru,last]
    have n6 : (6:K) ≠ 0 := by rw [show (6:K)=2*3 by norm_num];exact mul_ne_zero two three
    have n48 : (48:K) ≠ 0 := by rw [show (48:K)=16*3 by norm_num];exact mul_ne_zero n16 three
    field_simp [n6,n48]
    ring

theorem paired (hd : π d=0) (n : π l ≠ 0) (r : π t=π l) (r' : π t'=π l)
    (eq : t^2*(1+J*(v-1)) = l^2) (eq' : t'^2*(1+J*(w-1)) = l^2)
    (ih : 8*h=1) (p : Pair π d 1 a ((π a)^2/2) ((π a)^3/6) v w) :
    Pair π d l (first h l J*a) (middle (π h) (π l) (π J)*(π a)^2)
      (last (π l) (π J)*(π a)^3) t t' := by
  obtain ⟨b,c,c',rb,rc,rc',rfl,rfl⟩ := p
  obtain ⟨u,hu,ru⟩ := single π unit two three hd n r eq ih rb rc
  rw [show 1-d*a=1+d*(-a) by ring] at eq'
  obtain ⟨z,hz,rz⟩ := single π unit two three (a:= -a) (b:=b) (c:=c') hd n r' eq' ih
    (by rw [map_neg,rb];ring) (by rw [map_neg,rc'];ring)
  refine ⟨h*l*(3*(J*a)^2-4*(J*b)),u,z,?_,ru,?_,hu,?_⟩
  · simp only [map_mul,map_sub,map_pow,map_ofNat,rb,middle]
    field_simp
    ring
  · rw [rz,map_neg];ring
  · rw [hz];ring

#print axioms single
#print axioms paired

end
end Proofs.Beal.VariableOrbitRoomCubicCusp
