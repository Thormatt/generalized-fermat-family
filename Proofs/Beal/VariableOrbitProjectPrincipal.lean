module

public import Proofs.Beal.VariableOrbitProjectLength
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-! # Saturation of a vanishing section by its conjugate

Once the prescribed product of ideals contains the section, its conjugate
gives the entire norm divisor. This does not require the two ideals to be
coprime. A point and its conjugate may even coincide.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectPrincipal
open Polynomial VariableOrbitProjectLength
open scoped nonZeroDivisors
noncomputable section

variable {k : Type*} [Field k] {g q : ℕ} {a b : Fin g → k}

/-- Pairing conjugate ideals commutes with both the product over the disks
and the powers giving the prescribed local lengths. -/
theorem paired {R : Type*} [CommRing R] (ι : k[X] →+* R)
    (q : ℕ) {I I' J J' : Fin g → Ideal R}
    (left : ∀ i, I i * I' i = Ideal.span {ι (X-C (a i))})
    (right : ∀ i, J i * J' i = Ideal.span {ι (X-C (b i))}) :
    (∏ i, I i ^ q * J i) * (∏ i, I' i ^ q * J' i) =
      Ideal.span {ι (divisor q a b)} := by
  rw [← Finset.prod_mul_distrib,divisor,map_prod,←Ideal.prod_span_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_mul_mul_comm, ← mul_pow, left, right, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton, map_mul, map_pow]

/-- Equality of products, with one regular factor, upgrades membership to equality. -/
theorem cancel {R : Type*} [CommRing R] {I J : Ideal R} {x y : R}
    (hx : x ∈ I) (hy : y ∈ J) (reg : y ∈ R⁰)
    (prod : I * J = Ideal.span {x*y}) : I = Ideal.span {x} := by
  refine le_antisymm ?_ (I.span_singleton_le_iff_mem.mpr hx)
  intro z hz
  have hz' := Ideal.mul_mem_mul hz hy
  rw [prod, Ideal.mem_span_singleton] at hz'
  obtain ⟨w,hw⟩ := hz'
  apply Ideal.mem_span_singleton.mpr
  refine ⟨w, (mul_cancel_right_mem_nonZeroDivisors reg).mp ?_⟩
  rw [hw,mul_right_comm]

variable {f : k[X]} {I J : Ideal (QuadraticAlgebra k[X] f 0)}
    {z : QuadraticAlgebra k[X] f 0}

/-- Divisibility downstairs follows by taking the real coordinate. -/
theorem divides {P : k[X]} (hz : z ∈ I) (hs : star z ∈ J)
    (pair : I*J = Ideal.span {algebraMap k[X] _ P}) :
    P ∣ z.norm := by
  have hh := Ideal.mul_mem_mul hz hs
  rw [pair, Ideal.mem_span_singleton, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hh
  obtain ⟨w,hw⟩ := hh
  refine ⟨w.re, ?_⟩
  simpa only [QuadraticAlgebra.re_mul,QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.algebraMap_im,mul_zero,zero_mul,add_zero]
    using congrArg QuadraticAlgebra.re hw

theorem principal (hz : z ∈ I) (hs : star z ∈ J)
    (pair : I*J = Ideal.span {algebraMap k[X] _ (divisor q a b)})
    (mon : z.norm.Monic) (deg : z.norm.natDegree = g*(q+1)) :
    I = Ideal.span {z} := by
  have eq := equal mon deg.le (divides hz hs pair)
  rw [eq,QuadraticAlgebra.algebraMap_norm_eq_mul_star] at pair
  have reg : z ∈ (QuadraticAlgebra k[X] f 0)⁰ :=
    QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mp (mem_nonZeroDivisors_of_ne_zero mon.ne_zero)
  exact cancel hz hs (QuadraticAlgebra.star_mem_nonZeroDivisors reg) pair

#print axioms paired
#print axioms cancel
#print axioms divides
#print axioms principal
end
end Proofs.Beal.VariableOrbitProjectPrincipal
