module

public import Proofs.Beal.VariableOrbitMotionSign
import Mathlib.Tactic

/-! # A generator and the relative action in an arbitrary prime radical field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneRadical

open Polynomial VariableCover
open VariableOrbitMotionSign (rad irred)
open VariableExclusion (powerClass)
noncomputable section
set_option maxHeartbeats 900000

variable {q : ℕ} [hq : Fact q.Prime] {E : Type*} [Field E] {x : Eˣ} {ξ : E}

theorem roots (hξ : IsPrimitiveRoot ξ q) : (primitiveRoots q E).Nonempty :=
  ⟨ξ,(mem_primitiveRoots hq.out.pos).mpr hξ⟩

theorem ratio {y z : E} (hξ : IsPrimitiveRoot ξ q) (eq : y^q = z^q) :
    ∃ j : ℕ, y = ξ^j * z := by
  rw [← mem_nthRoots hq.out.pos,hξ.nthRoots_eq (rfl : z^q = z^q)] at eq
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp eq
  exact ⟨j,hj.symm⟩

variable (L : Type*) [Field L] [Algebra E L] [IsSplittingField E L (rad q x)]
    (hξ : IsPrimitiveRoot ξ q) (nx : powerClass q x ≠ 1)

def root (q : ℕ) [Fact q.Prime] (x : Eˣ) (L : Type*) [Field L] [Algebra E L]
    [IsSplittingField E L (rad q x)] : L :=
  rootOfSplitsXPowSubC (NeZero.pos q) (x:E) L

theorem root_pow : root q x L ^ q = algebraMap E L (x:E) :=
  rootOfSplitsXPowSubC_pow (x:E) L

include hξ nx in
theorem adjoin : Algebra.adjoin E {root q x L} = ⊤ :=
  Algebra.adjoin_root_eq_top_of_isSplittingField (roots hξ) (irred x nx) (root_pow L)

include hξ nx in
theorem period (τ : Gal(L/E)) : τ^q = 1 := by
  have := IsSplittingField.finiteDimensional L (rad q x)
  have := isGalois_of_isSplittingField_X_pow_sub_C (roots hξ) (irred x nx) L
  have card : Nat.card Gal(L/E) = q := (IsGalois.card_aut_eq_finrank E L).trans
    (finrank_of_isSplittingField_X_pow_sub_C (roots hξ) (irred x nx) L)
  rw [←card]
  exact pow_card_eq_one'

include hξ in
theorem power (τ : Gal(L/E)) :
    ∃ j : ℕ, ∀ n : ℕ, (τ^n) (root q x L) =
      ((algebraMap E L ξ)^j)^n * root q x L := by
  obtain ⟨j,hj⟩ := ratio (hξ.map_of_injective (algebraMap E L).injective)
    (show (τ (root q x L))^q = root q x L ^ q by rw [←map_pow,root_pow,τ.commutes])
  refine ⟨j,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have fix : τ ((algebraMap E L ξ)^j) = (algebraMap E L ξ)^j := by rw [map_pow,τ.commutes]
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,fix,hj,pow_succ,mul_assoc]

#print axioms period
#print axioms power

end
end Proofs.Beal.VariableOrbitRayOneRadical
