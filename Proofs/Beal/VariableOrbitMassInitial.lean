module

public import Proofs.Beal.VariableOrbitMassDegree
public import Proofs.Beal.VariableOrbitReverseRange
import Mathlib.Tactic

/-! # Bound the full initial segment using the Frobenius index -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassInitial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitBridgeLoss (Bad)
open VariableOrbitMassNonzero (Norm)
open VariableOrbitBernoulliNumerator (primitive)
variable {p n B : ℕ} [hp : Fact p.Prime]
local notation "h₀" => ((p-1)/2 : ℕ)
set_option maxHeartbeats 2600000
open VariableOrbitReverseRange (Initial)

theorem bound (k : ℕ) (large : 2<p) (S : Finset ℕ)
    (gt : ∀ q ∈ S, p < q) (lt : ∀ q ∈ S, 2*k+1 < q)
    (big : ∀ q ∈ S, p-1 ≤ B * orderOf (q:ZMod (p-1))) :
    #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)}
      ≤ 8*(k+1)^2*B*(Nat.divisors h₀).card := by
  let V (i : ℕ) := Bad p (2*i+1) S
  have cover : {q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k+1)} ⊆
      (range (k+1)).biUnion V := by
    intro q hq
    obtain ⟨mem,inst,bad⟩ := mem_filter.mp hq
    unfold Initial at bad
    push Not at bad
    obtain ⟨n,le,⟨i,rfl⟩,failure⟩ := bad
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨mem,inst,failure⟩⟩
  apply le_trans ((card_le_card cover).trans card_biUnion_le)
  calc
    _ ≤ ∑ _ ∈ range (k+1), (Nat.divisors h₀).card*(B*(8*(k+1))) := by
      refine sum_le_sum fun i hi => ?_
      have ii := mem_range.mp hi
      exact (VariableOrbitMassDegree.loss large ⟨i,rfl⟩ S gt
        (fun q hq => by have := lt q hq; omega) big).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul];ring

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassInitial
