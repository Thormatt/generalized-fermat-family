module

public import Proofs.Beal.VariableOrbitNearCost
public import Proofs.Beal.VariableOrbitMassPairs
import Mathlib.Tactic

/-! # The exceptional fraction for the initial degree cutoff on two scales -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearExtend
noncomputable section

open Filter Finset
open scoped Classical
open VariableOrbitBridgePrimes (allBox)
open VariableOrbitMassPairs (Good)
open VariableOrbitNearInitial (k)
open VariableOrbitReverseRange (Initial)

theorem sharp (K : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ t : ℕ, u≤t → t ≤ u^(2*K) →
    ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ allBox (t^64) → Good p u →
    u^5 * #{q ∈ allBox (t^104) | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k t u+1)} ≤
      33*t^104 := by
  filter_upwards [eventually_ge_atTop 3,VariableOrbitNearOrders.bound K,
    VariableOrbitNearDivisors.small K] with u big orders divs
  intro t le high p hp mem good
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  have large : 2<p := by have := Nat.le_self_pow (by decide : 64≠0) t; omega
  let B := {q ∈ allBox (t^104) | u^8 * orderOf ((q:ℕ) : ZMod (p-1)) < p-1}
  let S := allBox (t^104) \ B
  let F := fun q : ℕ => ∃ _ : Fact q.Prime, ¬ Initial p q (2*k t u+1)
  have low : u^6 * B.card ≤ 2*t^104 := orders t (by omega) high (p-1) (by omega) (by omega) good
  have scarce : u^5 * B.card ≤ t^104 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ ≤ u*(u^5*B.card) := Nat.mul_le_mul_right _ (by omega)
      _ = u^6*B.card := by ring
      _ ≤ _ := low
  have ord (q : ℕ) (hq : q ∈ S) : p-1 ≤ u^8 * orderOf (q : ZMod (p-1)) := by
    obtain ⟨win,ok⟩ := mem_sdiff.mp hq
    exact le_of_not_gt fun small => ok (mem_filter.mpr ⟨win,small⟩)
  have cost : u^5*(S.filter F).card ≤ 32*t^104 :=
    VariableOrbitNearCost.bound (big.trans le) le mem (divs t high _ (by omega)) S
      sdiff_subset ord
  have cover : (allBox (t^104)).filter F ⊆ B ∪ S.filter F := by
    intro q hq
    obtain ⟨win,bad⟩ := mem_filter.mp hq
    by_cases h : q ∈ B
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨win,h⟩,bad⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  omega

theorem bound (K : ℕ) (pos : 0<K) : ∀ᶠ u : ℕ in atTop, ∀ t : ℕ,
    u^K ≤ t → t ≤ u^(2*K) → ∀ p : ℕ, ∀ [Fact p.Prime], p ∈ allBox (t^64) → Good p u →
    u^4 * #{q ∈ allBox (t^104) | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k t u+1)} ≤
      t^104 := by
  filter_upwards [eventually_ge_atTop 33,sharp K] with u big h
  intro t low high p hp mem good
  have cost := h t ((Nat.le_self_pow pos.ne' u).trans low) high p mem good
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<33)
  refine (Nat.mul_le_mul_right _ big).trans ?_
  rwa [← mul_assoc,← pow_succ']

#print axioms sharp
#print axioms bound

end
end Proofs.Beal.VariableOrbitNearExtend
