module

public import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic

/-! # Truncated valuation as a count of scalar congruences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScore
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
variable {R : Type*} [CommMonoidWithZero R]

def hits (r : ℕ) (a x : R) := (range r).filter fun i => a^(i+1) ∣ x
def score (r : ℕ) (a x : R) := (hits r a x).card

theorem upper (r : ℕ) (a x : R) : score r a x ≤ r :=
  (card_le_card (filter_subset _ (range r))).trans_eq (card_range _)

theorem iff_dvd {r k : ℕ} (le : k ≤ r) (a x : R) :
    k ≤ score r a x ↔ a^k ∣ x := by
  constructor
  · intro low
    by_contra fail
    have small : hits r a x ⊆ range (k-1) := by
      intro i h
      have hi := (mem_filter.mp h).2
      rw [mem_range]
      by_contra! e
      exact fail ((pow_dvd_pow a (show k ≤ i+1 by omega)).trans hi)
    have bound := low.trans ((card_le_card small).trans_eq (card_range _))
    have ez : k=0 := by omega
    simp [ez] at fail
  · intro dvd
    suffices range k ⊆ hits r a x by simpa only [card_range,score] using card_le_card this
    intro i hi
    have lt := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (lt.trans_le le),
      (pow_dvd_pow a (show i+1 ≤ k from lt)).trans dvd⟩

theorem score_pow (r : ℕ) (a x : R) : a^(score r a x) ∣ x :=
  (iff_dvd (upper r a x) a x).mp le_rfl

theorem beyond {r : ℕ} {a x : R} (lt : score r a x < r) :
    ¬a^(score r a x+1) ∣ x :=
  (iff_dvd (Nat.succ_le_of_lt lt) a x).not.mp (Nat.not_succ_le_self _)

theorem exact_value {r : ℕ} {a x : R} (lt : score r a x < r) :
    emultiplicity a x = (score r a x : ℕ∞) := by
  exact (emultiplicity_eq_coe).mpr ⟨score_pow r a x,beyond lt⟩

#print axioms iff_dvd
#print axioms exact_value

end
end Proofs.Beal.VariableOrbitRoomScore
