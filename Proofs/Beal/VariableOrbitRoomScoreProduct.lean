module

public import Proofs.Beal.VariableOrbitRoomScore
import Mathlib.Tactic

/-! # A product test that handles simultaneous and repeated scalar zeros -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomScoreProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitRoomScore
open scoped Classical
variable {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {ι : Type*} {a : R}

theorem threshold (ha : Prime a) (r : ℕ) (s : Finset ι) (f : ι → R) :
    a^r ∣ ∏ i ∈ s, f i ↔ r ≤ ∑ i ∈ s, score r a (f i) := by
  by_cases big : ∃ i ∈ s, r ≤ score r a (f i)
  · obtain ⟨i,hi,h⟩ := big
    exact iff_of_true (((iff_dvd le_rfl a (f i)).mp h).trans (dvd_prod_of_mem f hi))
      (h.trans (single_le_sum (f:=fun j => score r a (f j)) (fun _ _ => Nat.zero_le _) hi))
  push Not at big
  rw [pow_dvd_iff_le_emultiplicity,Finset.emultiplicity_prod ha]
  have e : ∑ i ∈ s, emultiplicity a (f i) = ((∑ i ∈ s, score r a (f i) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i hi => exact_value (big i hi)
  rw [e]
  exact_mod_cast Iff.rfl

omit [IsCancelMulZero R] in
theorem layer (r : ℕ) (s : Finset ι) (f : ι → R) :
    ∑ i ∈ s, score r a (f i) =
      ∑ j ∈ range r, (s.filter fun i => a^(j+1) ∣ f i).card := by
  simp only [score,hits,card_filter]
  exact sum_comm

#print axioms threshold
#print axioms layer

end
end Proofs.Beal.VariableOrbitRoomScoreProduct
