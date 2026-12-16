module

public import Proofs.Beal.VariableOrbitBridgePrimes
public import Proofs.Beal.VariableOrbitBridgeScalars
import Mathlib.Tactic

/-! # Summing the two base-dependent scalar losses over the right-prime interval -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeDiscard
open Finset
open scoped Classical
open VariableOrbitBridgePrimes (box allBox)
open VariableOrbitRayShiftScalar (fermat)
set_option maxHeartbeats 1200000

section
variable {α β : Type*} (A : Finset α) (B : Finset β) (P : α × β → Prop)
  [DecidablePred P]

theorem rows :
    #{x ∈ A ×ˢ B | P x} = ∑ a ∈ A, #{b ∈ B | P (a,b)} := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  exact sum_congr rfl fun a _ => by rw [card_eq_sum_ones, sum_filter]

theorem columns :
    #{x ∈ A ×ˢ B | P x} = ∑ b ∈ B, #{a ∈ A | P (a,b)} := by
  rw [card_eq_sum_ones, sum_filter, sum_product, sum_comm]
  exact sum_congr rfl fun b _ => by rw [card_eq_sum_ones, sum_filter]

theorem rows_le {N : ℕ} (h : ∀ a ∈ A, #{b ∈ B | P (a,b)} ≤ N) :
    #{x ∈ A ×ˢ B | P x} ≤ A.card * N := by
  rw [rows]
  exact (sum_le_sum h).trans (by rw [sum_const, smul_eq_mul])

theorem columns_le {N : ℕ} (h : ∀ b ∈ B, #{a ∈ A | P (a,b)} ≤ N) :
    #{x ∈ A ×ˢ B | P x} ≤ B.card * N := by
  rw [columns]
  exact (sum_le_sum h).trans (by rw [sum_const, smul_eq_mul])

end

def Clear (p q : ℕ) [Fact q.Prime] : Prop :=
  (fermat p q:ZMod q) ≠ 0 ∧ ((p:ZMod q)-1)*fermat 2 q + (p:ZMod q)*fermat p q ≠ 0

theorem box_le (n : ℕ) : (box n).card ≤ n := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  omega

theorem column_all (t : ℕ) (big : 4*256^16 ≤ t) (q : ℕ) (mem : q ∈ allBox (t^104)) :
    #{p ∈ box (t^64) | ∃ _ : Fact q.Prime, ¬ Clear p q} ≤ 2*t^54 := by
  obtain ⟨i,pr⟩ := mem_filter.mp mem
  obtain ⟨lo,hi⟩ := mem_Ioc.mp i
  let _ : Fact q.Prime := ⟨pr⟩
  refine (card_le_card ?_).trans (VariableOrbitBridgeScalars.sharp big lo hi)
  intro p h
  obtain ⟨hp,_,bad⟩ := mem_filter.mp h
  obtain ⟨left,prime,_⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨left,prime,?_⟩
  simpa only [Clear, not_and_or, ne_eq, not_not] using bad

theorem column (t : ℕ) (big : 4*256^16 ≤ t) (q : ℕ) (mem : q ∈ box (t^104)) :
    #{p ∈ box (t^64) | ∃ _ : Fact q.Prime, ¬ Clear p q} ≤ 2*t^54 :=
  column_all t big q (VariableOrbitBridgePrimes.sub _ mem)

theorem discard_all (t : ℕ) (big : 4*256^16 ≤ t) :
    #{x ∈ box (t^64) ×ˢ allBox (t^104) | ∃ _ : Fact x.2.Prime, ¬ Clear x.1 x.2} ≤ 2*t^158 := by
  refine (columns_le _ _ _ (N:=2*t^54) (column_all t big)).trans ?_
  calc
    _ ≤ t^104 * (2*t^54) := Nat.mul_le_mul_right _ (VariableOrbitBridgePrimes.all_le _)
    _ = _ := by ring

theorem discard (t : ℕ) (big : 4*256^16 ≤ t) :
    #{x ∈ box (t^64) ×ˢ box (t^104) | ∃ _ : Fact x.2.Prime, ¬ Clear x.1 x.2} ≤ 2*t^158 := by
  refine (columns_le _ _ _ (N:=2*t^54) ?_).trans ?_
  · exact column t big
  · calc
      _ ≤ t^104 * (2*t^54) := Nat.mul_le_mul_right _ (box_le _)
      _ = _ := by ring

#print axioms rows
#print axioms columns
#print axioms rows_le
#print axioms columns_le
#print axioms discard
end Proofs.Beal.VariableOrbitBridgeDiscard
