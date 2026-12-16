module

public import Proofs.Beal.VariableOrbitPlaneSigned
public import Proofs.Beal.VariableOrbitPlaneEscape
import Mathlib.Tactic

/-! # Simultaneous density on the prime square and signed exclusion in a unique orientation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneAudit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitReverseRange (Initial)
open VariableOrbitReverseReduction (Late Shift)
variable {M N s r : ℕ} [NeZero M] [NeZero N] {ε : ℝ}
open VariableOrbitPlaneJoint (Ready Chosen)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftLateLift (Divisible)
open VariableMultiples (Excluded)
open VariableOrbitPlaneEscape (Rare escape)
open VariableOrbitPlaneSigned (Test Hit Success)

def Arithmetic : Prop :=
  ∀ {ε : ℝ} {M N s r : ℕ} [NeZero M] [NeZero N], 0<ε → s.Coprime M → r.Coprime N →
    Rare M N s r (fun x => EarlyFail ε x ∨ EarlyFail ε x.swap) ∧
    (4 ∣ M → 4 ∣ N → s%4=3 → r%4=3 → Rare M N s r (fun x => ¬ Chosen ε x))

def Signed : Prop :=
  (∀ {ε : ℝ} {p q : ℕ}, Ready ε p q → Hit ε (p,q) → Excluded p q ∧ Divisible p q) ∧
  ∀ {ε : ℝ} {M N s r : ℕ} [NeZero M] [NeZero N], 0<ε → s.Coprime M → r.Coprime N →
    4 ∣ M → 4 ∣ N → s%4=3 → r%4=3 → ¬ Rare M N s r (Hit ε) →
    ∀ n : ℕ, ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Success p q

set_option maxHeartbeats 3200000 in
theorem audit : Arithmetic ∧ (Laws → Signed) := by
  refine ⟨?_,fun laws => ⟨?_,?_⟩⟩
  · intro ε M N s r hm hn ep left right
    exact ⟨VariableOrbitPlaneMirror.bound ep left right,
      VariableOrbitPlaneJoint.bound ep left right⟩
  · intro ε p q sel hit
    exact VariableOrbitPlaneSigned.apply_test laws sel hit
  intro ε M N s r hm hn ep left right m l a b freq n
  have rare : Rare M N s r (fun x => ¬Chosen ε x) :=
    VariableOrbitPlaneJoint.bound ep left right m l a b
  obtain ⟨p,q,np,nq,pr,qr,ps,qt,hit,sel⟩ := escape (G:=Chosen ε) left right freq rare n
  exact ⟨p,q,np,nq,pr,qr,ps,qt,VariableOrbitPlaneSigned.exclude laws sel hit⟩

#print axioms audit

end
end Proofs.Beal.VariableOrbitPlaneAudit
