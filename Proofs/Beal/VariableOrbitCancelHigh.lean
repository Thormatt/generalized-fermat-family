module

public import Proofs.Beal.VariableOrbitCancelTail
public import Proofs.Beal.VariableOrbitReverseReduction
import Mathlib.Tactic

/-! # Summing visibility failures on large-order pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelDensity

def Pass (p q : ℕ) : Prop :=
  ∃ _ : Fact q.Prime, VariableOrbitReverseReduction.Shift p q

end Proofs.Beal.VariableOrbitCancelDensity

namespace Proofs.Beal.VariableOrbitCancelHigh
noncomputable section

open Finset
open scoped Classical
open VariableOrbitCancelTail (Wide)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitReverseReduction (Shift)
set_option maxHeartbeats 1200000

variable {X v : ℕ} (P Q : Finset ℕ)
    (qr : ∀ q ∈ Q, q.Prime ∧ q ≤ X)
    (loss : ∀ (q : ℕ) [Fact q.Prime], 2<q → q≤X →
      #{p ∈ P | Wide X v p q ∧ ¬ Shift p q} ≤ 96*v^22)

include qr loss

theorem bound :
    #{x ∈ P ×ˢ Q | Wide X v x.1 x.2 ∧ ¬ Pass x.1 x.2} ≤ Q.card*(96*v^22) := by
  apply VariableOrbitBridgeDiscard.columns_le
  intro q mem
  obtain ⟨pr,hi⟩ := qr q mem
  let hq : Fact q.Prime := ⟨pr⟩
  by_cases large : 2<q
  · refine (card_le_card ?_).trans (loss q large hi)
    intro p h
    obtain ⟨hp,w,f⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,w,fun pass => f ⟨hq,pass⟩⟩
  · have none (p : ℕ) : ¬ Wide X v p q := by
      rintro ⟨_,_,_,gt,_⟩
      exact large gt
    simp [none]

/-- The entire exceptional set, including small primes, equal primes and low orders. -/
theorem rate (big : 2≤v) (cap : v^32 ≤ X)
    (few : ∀ d : ℕ, d ≤ X → d.divisors.card ≤ v)
    (pl : ∀ p ∈ P, p.Prime ∧ p ≤ X)
    (lc : X ≤ v*P.card) (rc : X ≤ v*Q.card) :
    v * #{x ∈ P ×ˢ Q | ¬ Pass x.1 x.2} ≤ 3*(P ×ˢ Q).card := by
  have pos : 0<v := by omega
  have size : v*(96*v^22) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = 96*v^24 := by ring
      _ ≤ v^8*v^24 := Nat.mul_le_mul_right _ ((by decide : 96 ≤ 2^8).trans
        (Nat.pow_le_pow_left big 8))
      _ = v^32 := by rw [←pow_add]
      _ ≤ v*P.card := cap.trans lc
  have sub : {x ∈ P ×ˢ Q | ¬ Pass x.1 x.2} ⊆
      {x ∈ P ×ˢ Q | ¬ Wide X v x.1 x.2} ∪
      {x ∈ P ×ˢ Q | Wide X v x.1 x.2 ∧ ¬ Pass x.1 x.2} := by
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    by_cases w : Wide X v x.1 x.2
    · exact mem_union_right _ (mem_filter.mpr ⟨m,w,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨m,w⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [mul_add,show 3 = 2+1 by rfl,add_mul,one_mul]
  apply Nat.add_le_add (VariableOrbitCancelTail.rate big cap few P Q pl qr lc rc)
  refine (Nat.mul_le_mul_left v (bound P Q qr loss)).trans ?_
  rw [card_product,mul_left_comm,mul_comm P.card]
  exact Nat.mul_le_mul_left _ size

#print axioms bound
#print axioms rate

end
end Proofs.Beal.VariableOrbitCancelHigh
