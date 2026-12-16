module

public import Proofs.Beal.VariableOrbitPairCost
public import Proofs.Beal.VariableOrbitPairFourth
import Mathlib.Tactic

/-! # A uniform exceptional set for every exact order at once -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairExceptional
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

def Regular (X v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  spread Q p ≤ ((X:ℝ) / (v:ℝ)^5)^4

theorem markov (xp : 0<X) (vp : 0<v)
    (pr : ∀ p ∈ P, p.Prime) (total : ∑ p ∈ P, spread Q p ≤ (X:ℝ)^4*(v:ℝ)^6) :
    #{p ∈ P | ¬Regular X v Q p} ≤ v^26 := by
  let S := {p ∈ P | ¬Regular X v Q p}
  have pos : 0 < ((X:ℝ)/(v:ℝ)^5)^4 := by positivity
  have h : (S.card:ℝ) ≤ (v:ℝ)^26 := by
    apply le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _p ∈ S, ((X:ℝ) / (v:ℝ)^5)^4 := by simp
      _ ≤ ∑ p ∈ S, spread Q p := sum_le_sum fun p hp =>
        le_of_not_ge (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ P, spread Q p := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        let _ : Fact p.Prime := ⟨pr p hp⟩
        rw [VariableOrbitPairResidue.spread_eq]
        positivity
      _ ≤ (X:ℝ)^4*(v:ℝ)^6 := total
      _ = _ := by field_simp
  exact_mod_cast h

theorem bound (K : ℕ) (kp : 32 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p≤X) →
      (∀ q ∈ Q, q.Prime ∧ q≤X) →
      #{p ∈ P | ¬Regular X (u K X) Q p} ≤ (u K X)^26 := by
  filter_upwards [VariableOrbitPairCost.bound K kp, eventually_gt_atTop 0,
    (large K (by omega)).eventually (eventually_ge_atTop 10)] with X cost xp big
  intro P Q pr qr
  have p := fun a ha => (pr a ha).1
  exact markov xp (by omega) p (VariableOrbitPairFourth.total big p qr
    (fun R sub => cost P R pr sub))

#print axioms markov
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairExceptional
