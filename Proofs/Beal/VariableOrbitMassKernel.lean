module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # Cardinality of the kernel of a power map -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassKernel
noncomputable section
open Finset

/-- The exponent divides the product of the power and the order of its image. -/
theorem image (G : Type*) [CommGroup G] [Finite G] (d : ℕ) :
    Monoid.exponent G ∣ d * Nat.card (powMonoidHom d : G →* G).range := by
  let f := (powMonoidHom d : G →* G)
  apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
  intro x
  rw [pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp
    (f.range.orderOf_dvd_natCard (show x^d ∈ f.range from ⟨x,rfl⟩))

theorem bound (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    {d : ℕ} (hd : 0 < d) :
    #{x : G | x^d = 1} * Monoid.exponent G ≤ d * Fintype.card G := by
  let f := (powMonoidHom d : G →* G)
  have ker : #{x : G | x^d = 1} = Nat.card f.ker := by
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    rfl
  have size : Monoid.exponent G ≤ d * Nat.card f.range :=
    Nat.le_of_dvd (Nat.mul_pos hd Nat.card_pos) (image G d)
  rw [ker,← Nat.card_eq_fintype_card,← Subgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul_left _ size).trans_eq (mul_left_comm _ _ _)

#print axioms image
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassKernel
