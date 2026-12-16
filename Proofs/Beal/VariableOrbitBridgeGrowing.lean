module

public import Proofs.Beal.VariableOrbitBridgeDegree
public import Proofs.Beal.VariableOrbitReverseRange
import Mathlib.Tactic

/-! # A quadratic loss bound for a growing prefix of odd moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeGrowing
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitBridgeLoss (Bad)
open VariableOrbitBridgeDegree (loss)
open VariableOrbitReverseRange (Initial)

private theorem cost (n : ℕ) :
    ∑ i ∈ range n, (8*(2*i+1)+4) = 8*n^2+4*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];ring

/-- For large right primes each odd row costs at most its resultant budget.
There is no comparison between the number of rows and the conductor. -/
theorem above (k p : ℕ) [Fact p.Prime] (h : 2 < p) (S : Finset ℕ)
    (gt : ∀ q ∈ S, p < q) (lo : ∀ q ∈ S, 2*k+1 < q) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ (8*(k+1)^2+4*(k+1))*p := by
  let U (i : ℕ) := Bad p (2*i+1) S
  have sub : {q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)} ⊆
      (range (k+1)).biUnion U := by
    intro q hq
    obtain ⟨mem,inst,bad⟩ := mem_filter.mp hq
    unfold Initial at bad
    push Not at bad
    obtain ⟨n,le,⟨i,rfl⟩,failure⟩ := bad
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,inst,failure⟩⟩
  rw [← cost,sum_mul]
  refine ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum fun i hi => ?_)
  have := mem_range.mp hi
  exact loss h ⟨i,rfl⟩ S gt (fun q hq => by have := lo q hq; omega)

/-- Small right primes are charged just once for the entire prefix. -/
theorem finite (k p : ℕ) [Fact p.Prime] (h : 2 < p) (S : Finset ℕ)
    (gt : ∀ q ∈ S, p < q) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ (8*(k+1)^2+4*(k+1))*p + (2*k+1-p) := by
  let T := S.filter (fun q => 2*k+1 < q)
  have sub : {q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)} ⊆
      {q ∈ T | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)} ∪ Ioc p (2*k+1) := by
    intro q hq
    obtain ⟨mem,fail⟩ := mem_filter.mp hq
    exact mem_union.mpr ((lt_or_ge (2*k+1) q).imp
      (fun lt => mem_filter.mpr ⟨mem_filter.mpr ⟨mem,lt⟩,fail⟩)
      (fun le => mem_Ioc.mpr ⟨gt q mem,le⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (above k p h T (fun q hq => gt q (mem_filter.mp hq).1)
      (fun _ hq => (mem_filter.mp hq).2)) (by simp)))

theorem sharp (k p : ℕ) [Fact p.Prime] (h : 2 < p) (X : ℕ) :
    #{q ∈ Ioc p X | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ (8*(k+1)^2+4*(k+1))*p + (2*k+1-p) :=
  finite k p h (Ioc p X) (fun _ hq => (mem_Ioc.mp hq).1)

theorem quadratic (k p : ℕ) [Fact p.Prime] (h : 2 < p) (X : ℕ) :
    #{q ∈ Ioc p X | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ 12*(k+1)^2*p := by
  refine (sharp k p h X).trans ?_
  have small : 2*k+1-p ≤ (4*k*(k+1))*p := by
    cases k with
    | zero => simp [show 1 ≤ p by omega]
    | succ k => exact le_trans (Nat.sub_le ..) (le_trans (by nlinarith : 2*(k+1)+1 ≤ 4*(k+1)*(k+1+1))
        (Nat.le_mul_of_pos_right _ (by omega)))
  exact (Nat.add_le_add_left small _).trans (le_of_eq (by ring))

theorem bound (k p : ℕ) [Fact p.Prime] (h : 2 < p) (X : ℕ) :
    #{q ∈ Ioc p X | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ 64*(k+1)^2*p :=
  (quadratic k p h X).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

#print axioms above
#print axioms finite
#print axioms sharp
#print axioms quadratic
#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgeGrowing
