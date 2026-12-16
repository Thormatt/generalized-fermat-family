module

public import Proofs.Beal.VariableOrbitProjectPoint
import Mathlib.Tactic

/-! # Pairing point ideals by a simple horizontal derivative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPair
open Polynomial VariableOrbitProjectPoint
noncomputable section

variable {k : Type*} [Field k] {f : k[X]} {x y : k}

theorem factor (P : k[X]) (a : k) :
    ∃ G : k[X], P - C (P.eval a) = (X-C a)*G ∧ G.eval a = P.derivative.eval a := by
  obtain ⟨G,h⟩ : X-C a ∣ P-C (P.eval a) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  refine ⟨G,h,?_⟩
  simpa [derivative_mul] using (congrArg (fun F : k[X] => F.derivative.eval a) h).symm

private theorem span_pair {R : Type*} [CommRing R] (u v w : R)
    (dv : u ∣ v*w) :
    Ideal.span {u,v} * Ideal.span {u,w} ≤ Ideal.span {u} := by
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
  simp only [sup_le_iff, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_le_span_singleton]
  exact ⟨⟨dvd_mul_right _ _,dvd_mul_right _ _⟩,dvd_mul_left _ _,dv⟩

/-- If the derivative at the abscissa is nonzero, the two ideals over
that abscissa multiply to the horizontal principal ideal. The same
argument applies when the two points coincide. -/
theorem pair (root : f.eval x = y^2) (simple : f.derivative.eval x ≠ 0) :
    point f x y * point f x (-y) = Ideal.span {atX f (X-C x)} := by
  obtain ⟨G,hG,dG⟩ := factor f x
  have hv : atV f (X-C y) * atV f (X-C (-y)) = atX f (X-C x) * atX f G := by
    rw [← map_mul (atX f),← hG,root]
    simp only [map_sub,atV_X,atV_C,map_neg,← equation,map_pow]
    ring
  refine le_antisymm (span_pair _ _ _ (hv ▸ dvd_mul_right _ _)) ?_
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  let J := point f x y * point f x (-y)
  have main : atX f (X-C x) * atX f G ∈ J :=
    hv ▸ Ideal.mul_mem_mul (vertical f x y) (vertical f x (-y))
  have tail : atX f G - atX f (C (G.eval x)) ∈ point f x (-y) := by
    rw [← map_sub]
    exact (point f x (-y)).mem_of_dvd
      (map_dvd (atX f) (dvd_iff_isRoot.mpr (by simp [IsRoot])))
      (horizontal f _ _)
  have const := J.sub_mem main (Ideal.mul_mem_mul (horizontal f x y) tail)
  rw [mul_sub,sub_sub_cancel,dG] at const
  have unit := ((isUnit_iff_ne_zero.mpr simple).map C).map (atX f)
  have dvd : atX f (C (f.derivative.eval x)) ∣ 1 := unit.dvd
  exact J.mem_of_dvd (by simpa only [mul_one] using mul_dvd_mul_left (atX f (X-C x)) dvd) const

#print axioms factor
#print axioms pair
end
end Proofs.Beal.VariableOrbitProjectPair
