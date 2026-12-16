module

public import Proofs.Beal.VariableOrbitNearVariance
public import Proofs.Beal.VariableOrbitNearExtend
public import Proofs.Beal.VariableOrbitShiftPairs
import Mathlib.Tactic

/-! # Many right primes pass the growing test with full odd order -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearRetain
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical
open VariableOrbitBridgePrimes (box allBox)
open VariableOrbitNearRoot (u)
open VariableOrbitBridgeDeficit (count deviation)
open VariableOrbitReverseClass (classes)
open VariableOrbitMassPairs (Good)
set_option maxHeartbeats 2200000
open VariableOrbitNearInitial (k)
open VariableOrbitNearVariance (Rich)
open VariableOrbitReverseRange (Initial)

def Test (K t p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), VariableOrbitShiftPairs.Good (k t (u K t)) p q

theorem bound (K : ℕ) (pos : 0<K) : ∀ᶠ t : ℕ in atTop,
    ∀ Q : Finset ℕ, Q ⊆ allBox (t^104) →
    ∀ p ∈ box (t^64), Good p (u K t) → Rich K t Q p →
      t^104 < 2*(u K t)^2 * #{q ∈ Q | Test K t p q} := by
  filter_upwards [(VariableOrbitNearRoot.large K pos).eventually (VariableOrbitNearExtend.bound K pos),
      VariableOrbitNearRoot.scale K pos,(VariableOrbitNearRoot.large K pos).eventually
        (eventually_ge_atTop 2),eventually_gt_atTop 0] with t cost lim big tp
  intro Q sub p mem good rich
  obtain ⟨pr,many⟩ := rich
  let _ : Fact p.Prime := pr
  have mod := (mem_filter.mp mem).2.2
  let A := {q ∈ Q | Test K t p q}
  let D := {q ∈ allBox (t^104) | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k t (u K t)+1)}
  have loss : (u K t)^4 * D.card ≤ t^104 :=
    cost t lim.1 lim.2 p (VariableOrbitBridgePrimes.sub _ mem) good
  have cover : {q ∈ Q | ((q:ℕ):ZMod p) ∈ classes p} ⊆ A ∪ D := by
    intro q hq
    obtain ⟨ok,cls⟩ := mem_filter.mp hq
    let _ : Fact q.Prime := ⟨(mem_filter.mp (sub ok)).2⟩
    by_cases init : Initial p q (2*k t (u K t)+1)
    · have act := VariableOrbitReverseClass.family mod cls
      exact mem_union_left _ (mem_filter.mpr ⟨ok,pr,inferInstance,act.2.1,act.2.2.1,init⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨sub ok,inferInstance,init⟩)
  have total : t^104 ≤ (u K t)^2 * (A.card + D.card) :=
    many.trans (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le ..)))
  have small : 4*((u K t)^2*D.card) ≤ t^104 := by
    apply le_trans _ loss
    calc
      _ ≤ (u K t)^2*((u K t)^2*D.card) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have h := pow_pos tp 104
  rw [mul_add] at total
  change t^104 < 2*(u K t)^2*A.card
  rw [mul_assoc]
  omega

#print axioms bound

end
end Proofs.Beal.VariableOrbitNearRetain
