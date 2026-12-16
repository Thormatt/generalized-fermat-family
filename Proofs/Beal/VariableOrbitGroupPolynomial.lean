module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! # Ordinary polynomial coordinates for cyclic group algebras -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGroupPolynomial
open Polynomial Finset
noncomputable section

variable {R G : Type*} [CommSemiring R] [CommMonoid G] {n : ℕ} {g : G}

/-- Evaluation at the monomial corresponding to g. -/
def ev (g : G) : R[X] →+* MonoidAlgebra R G :=
  eval₂RingHom MonoidAlgebra.singleOneRingHom (MonoidAlgebra.of R G g)

/-- Record the first n powers of g in ascending order. -/
def repr (n : ℕ) (g : G) (a : MonoidAlgebra R G) : R[X] :=
  ∑ i ∈ range n, C (a.coeff (g^i)) * X^i

theorem ev_X : ev g (X : R[X])=MonoidAlgebra.of R G g := by
  simp [ev]

theorem ev_C (r : R) : ev g (C r)=MonoidAlgebra.single 1 r := by
  change eval₂ MonoidAlgebra.singleOneRingHom (MonoidAlgebra.of R G g) (C r) = _
  rw [eval₂_C]
  rfl

theorem ev_term (r : R) (i : ℕ) : ev g (C r * X^i)=MonoidAlgebra.single (g^i) r := by
  rw [map_mul,ev_C,map_pow,ev_X,←map_pow,MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single,one_mul,mul_one]

theorem powers (hg : orderOf g=n) : Set.InjOn (fun i : ℕ => g^i) (range n : Set ℕ) := by
  subst n
  exact pow_injOn_Iio_orderOf.mono (fun _ hi => mem_range.mp hi)

theorem ev_repr [Fintype G] (hg : orderOf g=n) (card : Fintype.card G=n)
    (a : MonoidAlgebra R G) : ev g (repr n g a) = a := by
  classical
  have full : (range n).image (fun i => g^i : ℕ → G)=univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn (powers hg),card_range,card]
  have split : (∑ u : G, MonoidAlgebra.single u (a.coeff u)) = a := by
    apply MonoidAlgebra.ext
    ext j
    simp [MonoidAlgebra.coeff_single]
  rw [←full,sum_image (powers hg)] at split
  simpa only [repr,map_sum,ev_term] using split

theorem onto [Fintype G] (hg : orderOf g=n) (card : Fintype.card G=n) :
    Function.Surjective (ev (R:=R) g) := fun a => ⟨_,ev_repr hg card a⟩

#print axioms ev_repr
#print axioms onto
end
end Proofs.Beal.VariableOrbitGroupPolynomial
