module

public import Proofs.Beal.VariableOrbitPairJoint
import Mathlib.Tactic

/-! # Exact order discrepancy, arbitrary right progression and signed implications -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairAudit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPlaneEscape (Rare)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
open VariableOrbitShiftLong (Short)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
set_option maxHeartbeats 2100000
open VariableOrbitPairRatio (share)
open VariableOrbitPairSparse (Sound OddOrder Ready)
open VariableOrbitCancelSigned (Last)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitNearRoot (u)

def Arithmetic : Prop :=
  (∀ (K : ℕ) {M N s r : ℕ} [NeZero M] [NeZero N], 32 ≤ K → s.Coprime M → r.Coprime N →
    ∀ᶠ X : ℕ in atTop,
      #{p ∈ primes M s X | ¬Distributed (u K X) (primes N r X) p} ≤ (u K X)^26) ∧
  (∀ {M N s r a : ℕ} [NeZero M] [NeZero N] {ε : ℝ}, 0<ε → s.Coprime M → r.Coprime N →
    0<a → 2^(a+1) ∣ M → s ≡ 1+2^a [MOD 2^(a+1)] →
      Tendsto (share M N s r (Ready ε)) atTop (𝓝 (1/(2:ℝ)^a))) ∧
  ∀ {ε : ℝ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime], Ready ε p q →
    Range p q ∧ Initial p q ⌊(q:ℝ)^(1/2-ε)⌋₊ ∧
    (VariableOrbitShiftGCD.Pass p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊) ∧
    (Short p q ↔ Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊)

def Signed : Prop :=
  (∀ {ε : ℝ} {p q : ℕ}, Sound ε p q → Last ε p q → Excluded p q ∧ Divisible p q) ∧
  ∀ {ε : ℝ} {M N s r : ℕ} [NeZero M] [NeZero N], 0<ε → s.Coprime M → r.Coprime N →
    ¬ Rare M N s r (fun x => Last ε x.1 x.2) →
    ∀ n : ℕ, ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Excluded p q ∧ Divisible p q

theorem audit : Arithmetic ∧ (Laws → Signed) := by
  refine ⟨⟨?_,?_,?_⟩,fun laws => ⟨?_,?_⟩⟩
  · intro K M N s r hm hn kp left right
    exact VariableOrbitPairJoint.all K kp left right
  · intro M N s r a hm hn ε ep left right pos dv cls
    exact VariableOrbitPairOrientation.fixed ep left right pos dv cls
  · intro ε p q hp hq ready
    exact VariableOrbitPairSparse.exact_test ready
  · intro ε p q sound last
    exact VariableOrbitPairGeneral.exclude laws sound last
  intro ε M N s r hm hn ep left right
  exact VariableOrbitPairGeneral.unbounded laws ep left right

#print axioms audit

end
end Proofs.Beal.VariableOrbitPairAudit
