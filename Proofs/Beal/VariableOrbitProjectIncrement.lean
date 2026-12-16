module

public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! # Polynomial increments for a system with affine reduction

The affine hypothesis is a polynomial identity over the residue ring.
An identity of polynomial functions on a finite field would be weaker.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectIncrement
open MvPolynomial
noncomputable section

variable {I R k : Type*} [CommRing R] [CommRing k]

theorem increment (f : MvPolynomial I R) {x y : I → R} {d : R}
    (h : ∀ i, d ∣ y i - x i) : d ∣ eval y f - eval x f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, eval_X, eval_X]
    convert dvd_add (dvd_mul_of_dvd_left hf (y i)) (dvd_mul_of_dvd_right (h i) (eval x f)) using 1
    ring

variable [Fintype I] {π : R} {red : R →+* k}

/-- The coefficientwise error from an affine lift has a common factor π. -/
theorem decompose (ker : ∀ x, red x = 0 ↔ π ∣ x) {f : MvPolynomial I R}
    {b : R} {A : I → R}
    (aff : map red f = C (red b) + ∑ i, C (red (A i)) * X i) :
    ∃ G : MvPolynomial I R, f = C b + (∑ i, C (A i) * X i) + C π * G := by
  have h : C π ∣ f - (C b + ∑ i, C (A i) * X i) := by
    rw [C_dvd_iff_map_hom_eq_zero red π ker]
    simp only [map_sub, map_add, map_C, map_sum, map_mul, map_X, aff, sub_self]
  obtain ⟨G,hG⟩ := h
  exact ⟨G,by rw [← hG, add_sub_cancel]⟩

/-- The linear part controls the next digit, even for an arbitrary scale d. -/
theorem scaled (ker : ∀ x, red x = 0 ↔ π ∣ x) {f : MvPolynomial I R}
    {b : R} {A : I → R}
    (aff : map red f = C (red b) + ∑ i, C (red (A i)) * X i)
    (x y : I → R) (d : R) :
    ∃ E : R, eval (fun i => x i + d * y i) f =
      eval x f + d * ((∑ i, A i * y i) + π * E) := by
  obtain ⟨G,rfl⟩ := decompose ker aff
  obtain ⟨E,hE⟩ := increment G (x := x) (y := fun i => x i + d * y i)
    (d := d) fun i => by simp
  refine ⟨E,?_⟩
  simp only [map_add, map_mul, map_sum, eval_C, eval_X]
  have shift : ∑ i, A i * (x i + d * y i) =
      (∑ i, A i * x i) + d * ∑ i, A i * y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [shift, sub_eq_iff_eq_add.mp hE]
  ring

#print axioms increment
#print axioms decompose
#print axioms scaled
end
end Proofs.Beal.VariableOrbitProjectIncrement
