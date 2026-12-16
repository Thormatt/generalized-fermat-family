module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

/-! # Multiplication by an element of a finite abelian group algebra -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCirculantUnit
open Matrix Multiplicative
noncomputable section

variable {A : Type*} [Fintype A] {R : Type*} [CommRing R]

def pack (v : A → R) : MonoidAlgebra R (Multiplicative A) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun i => v i.toAdd)

@[simp] theorem coeff (v : A → R) (i : Multiplicative A) : (pack v).coeff i = v i.toAdd :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply _) i

theorem bijective : Function.Bijective (pack (A := A) (R := R)) := by
  constructor
  · intro v w h
    funext i
    simpa only [coeff,toAdd_ofAdd] using congrArg (fun a => a.coeff (ofAdd i)) h
  intro x
  refine ⟨fun i => x.coeff (ofAdd i), MonoidAlgebra.ext (Finsupp.ext fun i => ?_)⟩
  rw [coeff,ofAdd_toAdd]

variable [AddCommGroup A]

/-- The convention for the row i and column j entry is v(i−j). -/
theorem product (v w : A → R) :
    pack v * pack w = pack (circulant v *ᵥ w) := by
  refine MonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [MonoidAlgebra.coeff_mul_apply_right,Finsupp.sum_fintype _ _ (fun _ => mul_zero _),coeff]
  refine Fintype.sum_equiv toAdd _ _ fun j => ?_
  simp only [coeff,circulant_apply,sub_eq_add_neg,toAdd_mul,toAdd_inv]

theorem unit_iff [DecidableEq A] (v : A → R) :
    IsUnit (pack v) ↔ IsUnit (circulant v).det := by
  rw [←isUnit_iff_isUnit_det,←mulVec_surjective_iff_isUnit]
  constructor
  · intro h w
    obtain ⟨b,hb⟩ := h.exists_right_inv
    obtain ⟨u,hu⟩ := bijective.2 (b * pack w)
    exact ⟨u,bijective.1 (by rw [←product,hu,←mul_assoc,hb,one_mul])⟩
  intro h
  obtain ⟨u,hu⟩ := bijective.2 (1 : MonoidAlgebra R (Multiplicative A))
  obtain ⟨w,hw⟩ := h u
  exact isUnit_iff_dvd_one.mpr ⟨pack w,by rw [product,hw,hu]⟩

#print axioms product
#print axioms unit_iff
end
end Proofs.Beal.VariableOrbitCirculantUnit
