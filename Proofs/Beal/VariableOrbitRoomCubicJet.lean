module

public import Proofs.Beal.VariableOrbitRoomCubicQuadratic
import Mathlib.Tactic

/-! # Four factors through degree three in an arbitrary commutative ring -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicJet
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {R : Type*} [CommRing R]

def Jet (d v r a b c : R) : Prop :=
  ∃ t, v = r + d*a + d^2*b + d^3*(c+d*t)

theorem mul {d v w r s a b c x y z : R} (hv : Jet d v r a b c) (hw : Jet d w s x y z) :
    Jet d (v*w) (r*s) (a*s+r*x) (b*s+a*x+r*y) (c*s+b*x+a*y+r*z) := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  refine ⟨i*(s+d*x+d^2*y+d^3*(z+d*j))+(r+d*a+d^2*b+d^3*c)*j
    +a*z+b*y+c*x+d*(b*z+c*y)+d^2*c*z,?_⟩
  ring

def all4 (f : Fin 4 → R) := f 0 + f 1 + f 2 + f 3

def two (r : R) (a b : Fin 4 → R) :=
  r^3 * all4 b + r^2 * (a 0*a 1+a 0*a 2+a 0*a 3+a 1*a 2+a 1*a 3+a 2*a 3)

def three (r : R) (a b c : Fin 4 → R) :=
  r^3 * all4 c + r^2 * (all4 a*all4 b-all4 (fun i => a i*b i)) +
    r*(a 0*a 1*a 2+a 0*a 1*a 3+a 0*a 2*a 3+a 1*a 2*a 3)

theorem four {d r : R} {v a b c : Fin 4 → R} (h : ∀ i, Jet d (v i) r (a i) (b i) (c i))
    (zero : all4 a=0) :
    ∃ t : R, v 0*v 1*v 2*v 3 =
      (r^4+d^2*two r a b)+d^3*(three r a b c+d*t) := by
  obtain ⟨t,eq⟩ := mul (mul (mul (h 0) (h 1)) (h 2)) (h 3)
  refine ⟨t,?_⟩
  unfold two three all4
  unfold all4 at zero
  linear_combination eq + d*r^3*zero

theorem identity (r x y z : R) (u : Fin 4 → R) (zero : all4 u=0) :
    3 * three r (fun i => x*u i) (fun i => y*u i^2) (fun i => z*u i^3) =
      all4 (fun i => u i^3)*(3*z*r^3-3*x*y*r^2+x^3*r) := by
  have e : u 3 = -(u 0+u 1+u 2) := by unfold all4 at zero;linear_combination zero
  simp only [three,all4,e]
  ring

#print axioms mul
#print axioms four
#print axioms identity

end
end Proofs.Beal.VariableOrbitRoomCubicJet
