module

public import Proofs.Beal.VariableOrbitPlaneRow
public import Proofs.Beal.VariableOrbitReverseRange
import Mathlib.Tactic

/-! # The initial segment in a square of prime pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneSegment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitBridgeLoss (Bad)
open VariableOrbitReverseRange (Initial)
variable {p B X : ℕ} [Fact p.Prime]
local notation "h₀" => ((p-1)/2 : ℕ)

/-- The row bound sums to (k+1)(4k+5) times the order and divisor costs. -/
theorem segment (k : ℕ) (large : 2<p) (S : Finset ℕ)
    (gt : ∀ q ∈ S, 2<q ∧ p≤q^2 ∧ p≠q) (lt : ∀ q ∈ S, 2*k+1<q)
    (big : ∀ q ∈ S, p-1 ≤ B*orderOf (q:ZMod (p-1))) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ (k+1)*(4*k+5)*B*(Nat.divisors h₀).card := by
  let V (i : ℕ) := Bad p (2*i+1) S
  have cover : {q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)} ⊆
      (range (k+1)).biUnion V := by
    intro q hq
    obtain ⟨mem,inst,bad⟩ := mem_filter.mp hq
    unfold Initial at bad
    push Not at bad
    obtain ⟨n,le,⟨i,rfl⟩,failure⟩ := bad
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,inst,failure⟩⟩
  have sum_rows (m : ℕ) : ∑ i ∈ range (m+1), (4*(2*i+1)+1) = (m+1)*(4*m+5) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  apply le_trans ((card_le_card cover).trans card_biUnion_le)
  calc
    _ ≤ ∑ i ∈ range (k+1), (Nat.divisors h₀).card*(B*(4*(2*i+1)+1)) := by
      refine sum_le_sum fun i hi => ?_
      have ii := mem_range.mp hi
      exact VariableOrbitPlaneRow.loss large ⟨i,rfl⟩ S gt
        (fun q hq => by have := lt q hq; omega) big
    _ = _ := by rw [←mul_sum,←mul_sum,sum_rows]; ring

theorem sharp (k : ℕ) (large : 2<p) (le : p≤X) (S : Finset ℕ)
    (gt : ∀ q ∈ S, 2<q ∧ q≤X ∧ X≤q^2 ∧ p≠q) (lt : ∀ q ∈ S, 2*k+1<q)
    (big : ∀ q ∈ S, p-1 ≤ B*orderOf (q:ZMod (p-1))) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ 8*(k+1)^2*B*(Nat.divisors h₀).card := by
  apply (segment k large S (fun q h => by
    obtain ⟨high,_,sq,ne⟩ := gt q h
    exact ⟨high,le.trans sq,ne⟩) lt big).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))

theorem bound (k : ℕ) (large : 2<p) (le : p≤X) (S : Finset ℕ)
    (gt : ∀ q ∈ S, 2<q ∧ q≤X ∧ X≤q^2 ∧ p≠q) (lt : ∀ q ∈ S, 2*k+1<q)
    (big : ∀ q ∈ S, p-1 ≤ B*orderOf (q:ZMod (p-1))) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ 16*(k+1)^2*B*(Nat.divisors h₀).card := by
  exact (sharp k large le S gt lt big).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

#print axioms segment
#print axioms sharp
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneSegment
