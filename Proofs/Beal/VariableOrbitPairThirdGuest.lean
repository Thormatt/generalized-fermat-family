module

public import Proofs.Beal.VariableOrbitPairAudit
public import Proofs.Beal.VariableOrbitPairThirdSigned
import Mathlib.Tactic

/-! # One-third density and a precise late-row loss threshold for arbitrary prime progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairThirdGuest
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
open VariableOrbitPairLimit (mean Levels)
variable {a : ℕ}
open VariableOrbitPairClass (rate)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitNearRoot (u)
open VariableOrbitPairThirdSigned (Loss)

def Arithmetic : Prop :=
  VariableOrbitPairAudit.Arithmetic ∧
  (∀ M s : ℕ, 0 < rate M s) ∧
  (∀ {ε : ℝ}, 0<ε → Tendsto (share 1 1 0 0 (Ready ε)) atTop (𝓝 (1/3))) ∧
  ∀ {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}, 0<ε → s.Coprime M → r.Coprime N →
    Tendsto (share M N s r OddOrder) atTop (𝓝 (rate M s)) ∧
    Tendsto (share M N s r (Ready ε)) atTop (𝓝 (rate M s)) ∧
    (Odd M → Tendsto (share M N s r (Ready ε)) atTop (𝓝 (1/3)))

def Signed : Prop :=
  VariableOrbitPairAudit.Signed ∧
  ∀ {ε : ℝ} {M N s r : ℕ} [NeZero M] [NeZero N], 0<ε → s.Coprime M → r.Coprime N →
    ∀ {t : ℝ}, t < rate M s →
    (∃ᶠ X : ℕ in atTop, share M N s r (Loss ε) X ≤ t) →
    ∀ n : ℕ, ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Excluded p q ∧ Divisible p q

theorem audit : Arithmetic ∧ (Laws → Signed) := by
  obtain ⟨ar,sig⟩ := VariableOrbitPairAudit.audit
  refine ⟨⟨ar,VariableOrbitPairClass.positive,?_,?_⟩,fun laws => ⟨sig laws,?_⟩⟩
  · exact fun ep => VariableOrbitPairThirdReady.all ep
  · intro M N s r hm hn ε ep left right
    exact ⟨VariableOrbitPairClass.limit left right,VariableOrbitPairClass.ready ep left right,
      VariableOrbitPairThirdReady.third ep left right⟩
  intro ε M N s r hm hn ep left right t less loss
  exact VariableOrbitPairThirdSigned.unbounded laws ep left right less loss

#print axioms audit

end
end Proofs.Beal.VariableOrbitPairThirdGuest
