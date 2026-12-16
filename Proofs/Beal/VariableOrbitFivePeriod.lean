module

public import Proofs.Beal.VariableOrbitGroupCoprime
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # An invertible combination of orbit rows forces full period -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFivePeriod
open Polynomial Finset VariableOrbitGroupPolynomial
noncomputable section

variable {G R : Type*} [CommGroup G] [CommRing R] {g : G} {n : ℕ}

theorem rotate {M : Type*} [AddCommMonoid M] (pos : 0 < n) (d : ℕ) (f : ℕ → M) :
    ∑ i ∈ range n, f ((d+i)%n) = ∑ i ∈ range n, f i := by
  let t (i : ℕ) := (d+i)%n
  have inj : Set.InjOn t (range n : Set ℕ) := by
    intro i hi j hj h
    have e : i%n=j%n := Nat.ModEq.add_left_cancel' d (show d+i ≡ d+j [MOD n] from h)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at e
  have onto : (range n).image t=range n :=
    eq_of_subset_of_card_le (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ pos)) (card_image_of_injOn inj).symm.le
  exact (sum_image (f:=f) inj).symm.trans (congrArg (fun s => ∑ i ∈ s, f i) onto)

/-- Stabilization in a test copy of the cyclic group algebra. The
evaluation variable h need not be the element g producing the row. -/
def Stable (g : G) (n : ℕ) (F : R[X]) : Prop :=
  ∀ h : G, h^n=1 → MonoidAlgebra.of R G (h^orderOf g) * ev h F = ev h F

namespace Stable
variable {F J : R[X]}

theorem add (a : Stable g n F) (b : Stable g n J) : Stable g n (F+J) := by
  intro h hn
  rw [map_add,mul_add,a h hn,b h hn]

theorem mul (a : Stable g n F) (J : R[X]) : Stable g n (F*J) := by
  intro h hn
  rw [map_mul,←mul_assoc,a h hn]

theorem row (gn : g^n=1) (pos : 0 < n) (a : MonoidAlgebra R G) :
    Stable g n (repr n g a) := by
  intro h hn
  have wrap (x : G) (hx : x^n=1) (i : ℕ) :
      x^((orderOf g+i)%n)=x^orderOf g*x^i := by
    rw [←pow_add]
    conv_rhs =>
      rw [←Nat.mod_add_div (orderOf g+i) n,pow_add,pow_mul,hx,one_pow,mul_one]
  simp only [VariableOrbitGroupPolynomial.repr,map_sum,ev_term,mul_sum]
  rw [←rotate pos (orderOf g) (fun i => MonoidAlgebra.single (h^i) (a.coeff (g^i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [wrap h hn,wrap g gn,pow_orderOf_eq_one,one_mul,MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single,one_mul]

theorem order [Nontrivial R] [Fintype G] [IsCyclic G] (card : Fintype.card G=n)
    (a : Stable g n F) (unit : IsCoprime F (X^n-1)) : orderOf g=n := by
  obtain ⟨h,hh⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=G)
  rw [Nat.card_eq_fintype_card,card] at hh
  have hn : h^n=1 := by rw [←hh,pow_orderOf_eq_one]
  have hu := (VariableOrbitGroupCoprime.test hh card F).mp unit
  have hd : h^orderOf g=1 := by
    apply MonoidAlgebra.of_injective (R:=R)
    rw [map_one]
    exact hu.mul_right_cancel ((a h hn).trans (one_mul _).symm)
  apply Nat.dvd_antisymm
  · rw [←card]
    exact orderOf_dvd_card
  rw [←hh]
  exact orderOf_dvd_of_pow_eq_one hd

end Stable

/-- No generator check is necessary when the certificate tests the
ordinary coefficient row itself. -/
theorem criterion [Nontrivial R] [Fintype G] [IsCyclic G] (card : Fintype.card G=n)
    (g : G) (a : MonoidAlgebra R G) :
    IsCoprime (repr n g a) (X^n-1) ↔ orderOf g=n ∧ IsUnit a := by
  constructor
  · intro h
    have gn : g^n=1 := by rw [←card]; exact pow_card_eq_one
    have pos : 0 < n := card ▸ Fintype.card_pos
    have e := (Stable.row gn pos a).order card h
    exact ⟨e,(VariableOrbitGroupCoprime.criterion e card a).mp h⟩
  rintro ⟨e,hu⟩
  exact (VariableOrbitGroupCoprime.criterion e card a).mpr hu

#print axioms criterion
#print axioms Stable.row
#print axioms Stable.order
end
end Proofs.Beal.VariableOrbitFivePeriod
