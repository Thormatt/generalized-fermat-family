module

public import Proofs.Beal.VariableOrbitRoomCubicRoot
public import Proofs.Beal.VariableParameters
import Mathlib.Tactic

/-! # Conjugate qth roots have a common integral quadratic coefficient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicPair
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomCubicRoot (second extract reduced)
variable {q m g : ℕ} [hq : Fact q.Prime] {R K : Type*} [CommRing R] [Field K]
    [CharP K q] (π : R →+* K)

/-- The even term is shared before reduction. At order three only the residue is specified. -/
def Pair (d o a : R) (b c : K) (v w : R) : Prop :=
  ∃ B C D : R, π B = b ∧ π C = c ∧ π D = -c ∧
    v = o+d*a+d^2*B+d^3*C ∧ w = o-d*a+d^2*B+d^3*D

theorem flip {d o a v w : R} {b c : K} (h : Pair π d o a b c v w) :
    Pair π d o (-a) b (-c) w v := by
  obtain ⟨B,C,D,hb,hc,hd,rfl,rfl⟩ := h
  exact ⟨B,D,C,hb,hd,by simpa using hc,by ring,by ring⟩

theorem small (q : ℕ) [Fact q.Prime] [CharP K q] (large : 7≤q)
    (n : ℕ) (hn : 0 < n) (lt : n<7) : (n:K) ≠ 0 :=
  (CharP.cast_eq_zero_iff K q n).not.mpr (Nat.not_dvd_of_pos_of_lt hn (by omega))

variable [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]
    (large : 7≤q) (hg : 2*g+1=q) (hm : 1≤m) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r)
local notation "e" => (q:R)^m

include large hg hm surj ker

theorem single {v a b c : R}
    (hv : v^q = 1+q*e*(a+q*e*b+q^2*e^2*c)) :
    ∃ z : R, v = 1+e*a+e^2*second q a b + e^3*z ∧ π z = (π a)^3/6 := by
  obtain ⟨y,hy,_⟩ := VariableCusp.qth_difference (π:=π) (m:=m) hg surj ker (δ:= -1)
    (v:=v) (c:=a+q*e*b+q^2*e^2*c) (by rw [hv,pow_succ'];ring)
  have h : v = 1+e*y := by linear_combination hy
  rw [h] at hv
  obtain ⟨z,hz,cz⟩ := extract π large (pow_ne_zero m (Nat.cast_ne_zero.mpr hq.out.ne_zero))
    (dvd_pow_self _ (by omega)) hv
  have n6 : (6:K) ≠ 0 := by simpa using small (K:=K) q large 6 (by decide) (by decide)
  refine ⟨z,?_,(eq_div_iff n6).mpr ((mul_comm ..).trans cz)⟩
  rw [h,hz]
  ring

theorem paired {v w a b c c' : R}
    (hv : v^q = 1+q*e*(a+q*e*b+q^2*e^2*c))
    (hw : w^q = 1+q*e*(-a+q*e*b+q^2*e^2*c')) :
    Pair π e 1 a ((π a)^2/2) ((π a)^3/6) v w := by
  obtain ⟨x,hx,rx⟩ := single π large hg hm surj ker hv
  obtain ⟨y,hy,ry⟩ := single π large hg hm surj ker hw
  have n2 : (2:K) ≠ 0 := by simpa using small (K:=K) q large 2 (by decide) (by decide)
  refine ⟨second q a b,x,y,(eq_div_iff n2).mpr ((mul_comm ..).trans (reduced π large a b)),
    rx,?_,hx,?_⟩
  · rw [ry,map_neg];ring
  · rw [hy,second,second];ring

#print axioms single
#print axioms paired

end
end Proofs.Beal.VariableOrbitRoomCubicPair
