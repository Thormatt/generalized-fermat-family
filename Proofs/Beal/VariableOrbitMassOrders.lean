module

public import Proofs.Beal.VariableOrbitMassKernel
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! # A uniform estimate for the number of small orders in a finite abelian group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassOrders
noncomputable section
open Finset

theorem bound (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (K N : ℕ) :
    K * #{x : G | K * orderOf x < N} * Monoid.exponent G ≤
      (Monoid.exponent G).divisors.card * N * Fintype.card G := by
  let e := Monoid.exponent G
  let D := e.divisors.filter fun d => K*d < N
  let T := fun d : ℕ => univ.filter fun x : G => x^d = 1
  have sub : (univ.filter fun x : G => K * orderOf x < N) ⊆ D.biUnion T := by
    intro x hx
    refine mem_biUnion.mpr ⟨orderOf x,mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Monoid.order_dvd_exponent x,Monoid.exponent_ne_zero_of_finite⟩,
      (mem_filter.mp hx).2⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,pow_orderOf_eq_one x⟩
  have small (d : ℕ) (hd : d ∈ D) : K * (T d).card * e ≤ N * Fintype.card G := by
    obtain ⟨div,lt⟩ := mem_filter.mp hd
    have pos := Nat.pos_of_mem_divisors div
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (VariableOrbitMassKernel.bound G pos)).trans
      ((mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ lt.le))
  calc
    _ ≤ K * (∑ d ∈ D, (T d).card) * e := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
    _ = ∑ d ∈ D, K * (T d).card * e := by rw [mul_sum,sum_mul]
    _ ≤ ∑ _ ∈ D, N * Fintype.card G := sum_le_sum small
    _ = D.card * N * Fintype.card G := by rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_filter_le _ _))

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassOrders
