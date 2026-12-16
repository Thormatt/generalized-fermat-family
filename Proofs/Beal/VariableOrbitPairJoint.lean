module

public import Proofs.Beal.VariableOrbitPairOrientation
public import Proofs.Beal.VariableOrbitPairSlices
import Mathlib.Tactic

/-! # Uniform distribution of all exact orders on the common prime square -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairJoint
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
open VariableOrbitPairExceptional (Regular)
open VariableOrbitMassPairs (Good)
variable [NeZero M] [NeZero N]
open VariableOrbitPairRatio (share)
open VariableOrbitPairUniform (Sample)

def Distributed (v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, ∀ d : ℕ, d∣p-1 →
    |(#{n ∈ Q | orderOf ((n:ℕ):ZMod p)=d}:ℝ) - (d.totient:ℝ)*
      ((Q.card:ℝ)/((p-1:ℕ):ℝ))| ≤ 2*Q.card/(v:ℝ)^3

theorem all (K : ℕ) (kp : 32 ≤ K) (left : s.Coprime M) (right : r.Coprime N) :
    ∀ᶠ X : ℕ in atTop,
      #{p ∈ primes M s X | ¬Distributed (u K X) (primes N r X) p} ≤ (u K X)^26 := by
  filter_upwards [VariableOrbitPairUniform.classes K kp left right] with X h
  obtain ⟨big,low,_,many,few⟩ := h
  refine le_trans (card_le_card ?_) few
  intro p hp
  obtain ⟨mem,no⟩ := mem_filter.mp hp
  let pr : Fact p.Prime := ⟨(VariableOrbitPlaneBox.mem.mp mem).1⟩
  refine mem_filter.mpr ⟨mem,fun ok => no ⟨pr,fun d dv => ?_⟩⟩
  exact VariableOrbitPairApprox.exact_order _ (fun q hq => (VariableOrbitPlaneBox.mem.mp hq).1)
    (by omega) low many ok.1 ok.2 dv

#print axioms all

end
end Proofs.Beal.VariableOrbitPairJoint
