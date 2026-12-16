module

public import Proofs.Beal.VariableOrbitGroupKernel
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! # The cyclic group algebra unit test as one polynomial gcd -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGroupCoprime
open Polynomial VariableOrbitGroupPolynomial VariableOrbitGroupKernel
noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G] {n : ℕ} {g : G}
variable (hg : orderOf g=n) (card : Fintype.card G=n)
include hg card

section Ring
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- F can be any polynomial expression for the group algebra element,
including one assembled from products before reducing its degree. -/
theorem test (F : R[X]) : IsCoprime F (X^n-1) ↔ IsUnit (ev g F) := by
  have pos : 0 < n := card ▸ Fintype.card_pos
  constructor
  · intro h
    simpa only [relation hg,isCoprime_zero_right] using h.map (ev g)
  intro h
  obtain ⟨b,hb⟩ := h.exists_right_inv
  obtain ⟨B,rfl⟩ := onto hg card b
  have rel : ev g (1-F*B)=0 := by rw [map_sub,map_one,map_mul,hb,sub_self]
  obtain ⟨Q,hQ⟩ := (kernel hg pos _).mp rel
  exact ⟨B,Q,by rw [mul_comm B,mul_comm Q,←hQ,add_sub_cancel]⟩

theorem criterion (a : MonoidAlgebra R G) :
    IsCoprime (repr n g a) (X^n-1) ↔ IsUnit a := by
  rw [test hg card,ev_repr hg card]

end Ring

section Field
variable {k : Type*} [Field k] [DecidableEq k]

theorem gcd_test (F : k[X]) :
    normalize (EuclideanDomain.gcd F (X^n-1))=1 ↔ IsUnit (ev g F) := by
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,test hg card]

theorem gcd_criterion (a : MonoidAlgebra k G) :
    normalize (EuclideanDomain.gcd (repr n g a) (X^n-1))=1 ↔ IsUnit a := by
  rw [gcd_test hg card,ev_repr hg card]

end Field

#print axioms test
#print axioms criterion
#print axioms gcd_test
#print axioms gcd_criterion
end
end Proofs.Beal.VariableOrbitGroupCoprime
