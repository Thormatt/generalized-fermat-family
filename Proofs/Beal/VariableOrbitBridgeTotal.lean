module

public import Proofs.Beal.VariableOrbitBridgeVariance
import Mathlib.Tactic

/-! # Sum the residue variances over all primes in a dyadic interval -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeTotal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitBridgeFrequencies
open VariableOrbitBridgeSieve (coeff width)
open VariableOrbitBridgeVariance (V)
variable {X t : ℕ} {S Q : Finset ℕ}

theorem expand (Q S : Finset ℕ) : ∑ p ∈ S, V Q p =
    ∑ i ∈ family S, ‖coeff Q i‖^2 := by
  unfold family
  rw [sum_biUnion]
  · refine sum_congr rfl fun p hp => ?_
    rw [sum_image]
    · rfl
    intro a ha b hb e
    exact congrArg Prod.snd e
  intro p hp r hr ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,e⟩ := mem_image.mp hy
  exact ne (congrArg Prod.fst e.symm)

theorem bound (big : 2048 ≤ t) (b : Band (t^64) S) (sub : Q ⊆ range (width t))
    (small : Q.card ≤ t^104) : ∑ p ∈ S, V Q p ≤ (t:ℝ)^234 := by
  rw [expand]
  calc
    _ ≤ Q.card * VariableOrbitBridgeGram.cost (t^64) (width t) :=
      VariableOrbitBridgeSieve.bound b sub
    _ ≤ (Q.card:ℝ)*(t:ℝ)^130 :=
      mul_le_mul_of_nonneg_left (VariableOrbitBridgeSieve.budget big) (by positivity)
    _ ≤ (t:ℝ)^104*(t:ℝ)^130 := mul_le_mul_of_nonneg_right (by exact_mod_cast small)
      (by positivity)
    _ = _ := by rw [← pow_add]

#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgeTotal
