module

public import Proofs.Beal.VariableOrbitProjectPrincipal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! # Affine coordinates and point ideals for the scaled double cover -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPoint
open Polynomial
noncomputable section

variable {k : Type*} [Field k] (f : k[X])

abbrev Coordinates := QuadraticAlgebra k[X] f 0
abbrev atX := algebraMap k[X] (Coordinates f)
abbrev scalar := (atX f).comp C
abbrev ordinate : Coordinates f := QuadraticAlgebra.omega
def atV := eval₂RingHom (scalar f) (ordinate f)

@[simp] theorem atV_X : atV f X = ordinate f := eval₂_X ..
@[simp] theorem atV_C (a : k) : atV f (C a) = atX f (C a) := eval₂_C ..

theorem equation : (ordinate f)^2 = atX f f := by
  rw [sq,ordinate,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]

theorem expansion (z : Coordinates f) :
    z = atX f z.re + ordinate f * atX f z.im := by
  apply QuadraticAlgebra.ext <;> simp [ordinate,QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega]

def point (x y : k) : Ideal (Coordinates f) :=
  Ideal.span {atX f (X-C x),atV f (X-C y)}

theorem horizontal (x y : k) : atX f (X-C x) ∈ point f x y :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem vertical (x y : k) : atV f (X-C y) ∈ point f x y :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The involution transports the ideal even for a fixed point. -/
theorem conjugate (x y : k) :
    (point f x y).map (starRingEnd _) = point f x (-y) := by
  have ax (P : k[X]) : starRingEnd (Coordinates f) (atX f P) = atX f P := by
    apply QuadraticAlgebra.ext <;> simp [starRingEnd_apply]
  have av : starRingEnd (Coordinates f) (ordinate f) = -ordinate f := by
    apply QuadraticAlgebra.ext <;> simp [starRingEnd_apply,ordinate,
      QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega]
  have eq : starRingEnd _ (atV f (X-C y)) = -atV f (X-C (-y)) := by
    simp only [map_sub,atV_X,atV_C,av,ax,map_neg]
    ring
  rw [point,point,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,ax,eq,
    Ideal.span_pair_neg]

private theorem sep {R : Type*} [CommRing R] (φ : k[X] →+* R)
    {I J : Ideal R} {a b : k} (hi : φ (X-C a) ∈ I) (hj : φ (X-C b) ∈ J) (ne : a ≠ b) :
    IsCoprime I J := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  have h := (I ⊔ J).sub_mem (Ideal.mem_sup_right hj) (Ideal.mem_sup_left hi)
  rw [← map_sub,sub_sub_sub_cancel_left,← map_sub] at h
  exact Ideal.eq_top_of_isUnit_mem _ h (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C).map φ)

theorem separate_x {x x' y y' : k} (ne : x ≠ x') :
    IsCoprime (point f x y) (point f x' y') :=
  sep _ (horizontal f x y) (horizontal f x' y') ne

theorem separate_y {x x' y y' : k} (ne : y ≠ y') :
    IsCoprime (point f x y) (point f x' y') :=
  sep _ (vertical f x y) (vertical f x' y') ne

#print axioms equation
#print axioms expansion
#print axioms conjugate
#print axioms separate_x
#print axioms separate_y
end
end Proofs.Beal.VariableOrbitProjectPoint
