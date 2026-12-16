module

public import Proofs.Beal.VariableOrbitPairVariance
public import Proofs.Beal.VariableOrbitPairExact
public import Proofs.Beal.VariableOrbitPlaneBox
import Mathlib.Tactic

/-! # An aggregate fourth-power discrepancy bound from the prime product sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairFourth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPairResidue (spread)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitBridgeVariance (V)
open VariableOrbitPairUnique (products squares)
variable {X v K M N s r : ℕ} {P Q : Finset ℕ}
set_option maxHeartbeats 2200000

def Sieve (X v : ℕ) (P : Finset ℕ) : Prop :=
  ∀ R : Finset ℕ, R ⊆ Finset.range (X^2+1) →
    ∑ p ∈ P, V R p ≤ (R.card:ℝ)*(X:ℝ)^2*(v:ℝ)^5

theorem total (pos : 10≤v) (pr : ∀ p ∈ P, p.Prime)
    (qr : ∀ q ∈ Q, q.Prime ∧ q≤X) (sieve : Sieve X v P) :
    ∑ p ∈ P, spread Q p ≤ (X:ℝ)^4 * (v:ℝ)^6 := by
  have sz : Q.card ≤ X := by
    have sub : Q ⊆ Ioc 0 X := fun q h => mem_Ioc.mpr ⟨(qr q h).1.pos,(qr q h).2⟩
    simpa using card_le_card sub
  have win : products Q ⊆ Finset.range (X^2+1) := by
    intro n hn
    obtain ⟨a,ha,b,hb,rfl⟩ := VariableOrbitPairUnique.mem_products.mp hn
    rw [mem_range,pow_two]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (qr _ ha).2 (qr _ hb).2)
  have aux (R : Finset ℕ) (sub : R ⊆ products Q) :
      ∑ p ∈ P, V R p ≤ (X:ℝ)^2*(X:ℝ)^2*(v:ℝ)^5 := by
    have b := (card_le_card sub).trans
      ((VariableOrbitPairUnique.card_products Q).trans (Nat.pow_le_pow_left sz 2))
    refine le_trans (sieve R (sub.trans win)) ?_
    gcongr
    exact_mod_cast b
  calc
    _ ≤ ∑ p ∈ P, (8 * V (products Q) p + 2 * V (squares Q) p) := by
      refine sum_le_sum fun p hp => ?_
      let _ : Fact p.Prime := ⟨pr p hp⟩
      exact VariableOrbitPairVariance.bound Q fun q h => (qr q h).1
    _ ≤ 8*((X:ℝ)^2*(X:ℝ)^2*(v:ℝ)^5) + 2*((X:ℝ)^2*(X:ℝ)^2*(v:ℝ)^5) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (aux _ (Finset.Subset.refl _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (aux _ (VariableOrbitPairUnique.subset Q)) (by norm_num))
    _ = (X:ℝ)^4 * ((v:ℝ)^5 * 10) := by ring
    _ ≤ _ := by rw [pow_succ (v:ℝ) 5];gcongr;exact_mod_cast pos

#print axioms total

end
end Proofs.Beal.VariableOrbitPairFourth
