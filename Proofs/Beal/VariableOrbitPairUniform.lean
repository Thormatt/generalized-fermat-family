module

public import Proofs.Beal.VariableOrbitPairExceptional
public import Proofs.Beal.VariableOrbitNearDivisors
import Mathlib.Tactic

/-! # Simultaneous exact-order estimates for almost all prime moduli -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairUniform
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

def Sample (X v : ℕ) (Q : Finset ℕ) (p : ℕ) : Prop :=
  Regular X v Q p ∧ (p-1).divisors.card ≤ v

theorem bound (K : ℕ) (kp : 32 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p≤X) →
      (∀ q ∈ Q, q.Prime ∧ q≤X) →
      #{p ∈ P | ¬Sample X (u K X) Q p} ≤ (u K X)^26 := by
  have pos : 0<K := by omega
  filter_upwards [VariableOrbitPairExceptional.bound K kp, scale K pos,
    (large K pos).eventually (VariableOrbitNearDivisors.power (2*K))] with X h sc d
  intro P Q pr qr
  refine le_trans (card_le_card ?_) (h P Q pr qr)
  intro p hp
  obtain ⟨mem,bad⟩ := mem_filter.mp hp
  have le := (pr p mem).2.trans sc.2
  exact mem_filter.mpr ⟨mem,fun g => bad ⟨g,d _ (by omega)⟩⟩

theorem classes (K : ℕ) (kp : 32 ≤ K) (left : s.Coprime M) (right : r.Coprime N) :
    ∀ᶠ X : ℕ in atTop, let v := u K X
    let P := primes M s X
    let Q := primes N r X
    10≤v ∧ v^32≤X ∧ X≤v*P.card ∧ X≤v*Q.card ∧ #{p ∈ P | ¬Sample X v Q p} ≤ v^26 := by
  have pos : 0<K := by omega
  filter_upwards [bound K kp, VariableOrbitPlaneBox.all K pos left,
    VariableOrbitPlaneBox.all K pos right, (large K pos).eventually (eventually_ge_atTop 10)]
    with X h l r' big
  exact ⟨big,(Nat.pow_le_pow_right (by omega) kp).trans (lower K pos X),l,r',
    h _ _ (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩)
          (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩)⟩

#print axioms bound
#print axioms classes

end
end Proofs.Beal.VariableOrbitPairUniform
