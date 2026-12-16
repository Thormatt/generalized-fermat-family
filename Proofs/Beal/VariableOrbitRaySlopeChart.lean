module

public import Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic.Ring

/-! # Projective charts for the split quotient test

The cross product is homogeneous in both coordinates and antisymmetric
under exchanging them. Thus one affine chart suffices at every prime.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeChart

def Row (q : ℕ) (x y a b : ZMod (q^2)) : Prop :=
  let L := (a+b*x)*(b+a*y)
  let R := (b+a*x)*(a+b*y)
  L^q*R=R^q*L

def Axis (q : ℕ) (a b : ZMod (q^2)) : Prop :=
  a = 0 ∨ b = 0 ∨ a = b ∨ a+b = 0

variable {q : ℕ} {a b x y : ZMod (q^2)}

theorem Row.swap (e : Row q x y a b) : Row q x y b a := Eq.symm e

theorem Row.scale (e : Row q x y a b) (c : ZMod (q^2)) :
    Row q x y (c*a) (c*b) := by
  dsimp only [Row] at e ⊢
  rw [show (c*a+c*b*x)*(c*b+c*a*y) = c^2*((a+b*x)*(b+a*y)) by ring,
      show (c*b+c*a*x)*(c*a+c*b*y) = c^2*((b+a*x)*(a+b*y)) by ring,
      mul_pow (c^2), mul_pow (c^2)]
  rw [mul_mul_mul_comm ((c^2)^q) _ (c^2), e,
      mul_mul_mul_comm ((c^2)^q) (c^2)]

theorem Axis.swap (h : Axis q a b) : Axis q b a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.symm))
  exact Or.inr (Or.inr (Or.inr ((add_comm b a).trans h)))

private theorem affine (hb : IsUnit b)
    (chart : ∀ z : ZMod (q^2), (∀ x y, Row q x y a b → Row q x y z 1) →
      z=0 ∨ z=1 ∨ z+1=0) : Axis q a b := by
  obtain ⟨c,hc⟩ := hb.exists_left_inv
  have cu : IsUnit c := isUnit_iff_exists_inv.mpr ⟨b,hc⟩
  rcases chart (c*a) (fun x y r => by simpa only [hc] using r.scale c) with h | h | h
  · exact Or.inl (cu.mul_right_eq_zero.mp h)
  · exact Or.inr (Or.inr (Or.inl (cu.mul_left_cancel (h.trans hc.symm))))
  right; right; right
  exact cu.mul_right_eq_zero.mp (by rw [mul_add,hc,h])

theorem good (a b : ZMod (q^2)) (hp : IsUnit a ∨ IsUnit b)
    (chart : ∀ z : ZMod (q^2), (∀ x y, Row q x y a b → Row q x y z 1) →
      z=0 ∨ z=1 ∨ z+1=0) : Axis q a b := by
  rcases hp with ha | hb
  · exact (affine (a := b) ha (fun z h => chart z fun x y r => h x y r.swap)).swap
  exact affine hb chart

def red (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

theorem primitive [Fact q.Prime] {a b : ℤ} (h : IsCoprime a b) :
    IsUnit (a : ZMod (q^2)) ∨ IsUnit (b : ZMod (q^2)) := by
  have hc : IsCoprime (a : ZMod (q^2)) (b : ZMod (q^2)) := h.intCast
  by_cases ha : red q (a : ZMod (q^2)) = 0
  · right
    apply VariableSlope.unit
    intro hb
    change red q (b : ZMod (q^2)) = 0 at hb
    obtain ⟨u,v,e⟩ := hc
    have he := congrArg (red q) e
    rw [map_add,map_mul,map_mul,ha,hb,mul_zero,mul_zero,zero_add,map_one] at he
    exact zero_ne_one he
  exact Or.inl (VariableSlope.unit ha)

end Proofs.Beal.VariableOrbitRaySlopeChart

#print axioms Proofs.Beal.VariableOrbitRaySlopeChart.good
#print axioms Proofs.Beal.VariableOrbitRaySlopeChart.primitive
