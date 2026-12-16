module

public import Proofs.Beal.VariableOrbitMassInterval
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-! # Low multiplicative orders modulo a prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelTail

def Wide (X v p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), 2<p ∧ 2<q ∧ p≠q ∧ v^5+1<p ∧
    X ≤ v^7 * orderOf (q:ZMod p) ∧ p ≤ v^5 * orderOf (q:ZMod p)

end Proofs.Beal.VariableOrbitCancelTail

namespace Proofs.Beal.VariableOrbitCancelLow
noncomputable section

open Finset
open scoped Classical

def low (v p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (univ.filter fun x : (ZMod p)ˣ => v^5 * orderOf x < p).image Units.val

variable {v p : ℕ} [hp : Fact p.Prime]

theorem mem {q : ℕ} (cop : q.Coprime p) (small : v^5 * orderOf (q : ZMod p) < p) :
    (q : ZMod p) ∈ low v p := by
  let x := ZMod.unitOfCoprime q cop
  have eq : (x : ZMod p) = q := ZMod.coe_unitOfCoprime q cop
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,by rwa [←orderOf_units,eq]⟩,eq⟩

theorem bound (pos : 0<v) (few : (p-1).divisors.card ≤ v) :
    v^4 * (low v p).card ≤ p := by
  have h := VariableOrbitMassOrders.bound (ZMod p)ˣ (v^5) p
  rw [IsCyclic.exponent_eq_card (α:=(ZMod p)ˣ),Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime hp.out] at h
  have pp := Nat.sub_pos_of_lt hp.out.one_lt
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pp)
  calc
    _ = v^5 * (low v p).card * (p-1) := by ring
    _ ≤ v^5 * #{x : (ZMod p)ˣ | v^5 * orderOf x < p} * (p-1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le)
    _ ≤ (p-1).divisors.card * p * (p-1) := h
    _ ≤ v * p * (p-1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)
    _ = p * (v*(p-1)) := by ring

#print axioms mem
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelLow
