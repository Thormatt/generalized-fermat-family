module

public import Proofs.Beal.VariableOrbitPairCoset
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Counting prime residues in subgroups of the nonzero residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairUnits
noncomputable section

open Finset
open scoped Classical
variable {p : ℕ}
local notation "U" => (ZMod p)ˣ
set_option maxHeartbeats 1200000

def count (Q : Finset ℕ) (H : Subgroup U) : ℕ :=
  #{n ∈ Q | ∃ a ∈ H, (a : ZMod p) = ((n : ℕ) : ZMod p)}

def fiber (Q : Finset ℕ) (x : U) : Finset ℕ := {n ∈ Q | ((n : ℕ) : ZMod p) = x}

def weight (Q : Finset ℕ) (x : U) : ℝ := (fiber Q x).card

theorem sum (Q : Finset ℕ) (S : Finset U) :
    ∑ x ∈ S, weight Q x = (#{n ∈ Q | ((n : ℕ) : ZMod p) ∈ S.image Units.val}:ℝ) := by
  have h := sum_card_fiberwise_eq_card_filter Q (S.image Units.val)
    (fun n : ℕ => (n:ZMod p))
  rw [sum_image Units.val_injective.injOn] at h
  unfold weight fiber
  exact_mod_cast h

theorem subgroup (Q : Finset ℕ) [NeZero p] (H : Subgroup U) :
    ∑ x ∈ (H : Set U).toFinset, weight Q x = (count Q H:ℝ) := by
  rw [sum,count]
  apply congrArg (fun T : Finset ℕ => (T.card:ℝ))
  ext n
  simp only [mem_filter,mem_image,Set.mem_toFinset,SetLike.mem_coe]

theorem total [hp : Fact p.Prime] (Q : Finset ℕ) (pr : ∀ n ∈ Q, n.Prime) :
    ∑ x : U, weight Q x = ((Q.erase p).card:ℝ) := by
  rw [sum]
  apply congrArg (fun T : Finset ℕ => (T.card:ℝ))
  ext n
  rw [mem_filter,mem_erase]
  constructor
  · rintro ⟨h,i⟩
    obtain ⟨x,_,eq⟩ := mem_image.mp i
    exact ⟨fun e => x.ne_zero (eq.trans (by rw [e,ZMod.natCast_self])),h⟩
  rintro ⟨ne,h⟩
  have co := (Nat.coprime_primes (pr _ h) hp.out).mpr ne
  exact ⟨h,mem_image.mpr ⟨ZMod.unitOfCoprime n co,mem_univ _,ZMod.coe_unitOfCoprime n co⟩⟩

#print axioms subgroup
#print axioms total

end
end Proofs.Beal.VariableOrbitPairUnits
