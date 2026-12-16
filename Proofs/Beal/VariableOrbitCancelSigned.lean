module

public import Proofs.Beal.VariableOrbitCancelJoint
import Mathlib.Tactic

/-! # A positive upper proportion of late-row successes suffices for unbounded signed exclusions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelSigned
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
open VariableOrbitShiftLong (Short)
local notation "V" => VariableOrbitCancelDensity.Pass
set_option maxHeartbeats 2600000
open VariableOrbitCancelJoint (Active Good)
open VariableOrbitPlaneSigned (Success)

def Last (ε : ℝ) (p q : ℕ) : Prop :=
  ∃ (_ : Fact p.Prime) (_ : Fact q.Prime), Odd (orderOf (q:ZMod p)) ∧
    Late p q ⌊(q:ℝ)^(1/2-ε)⌋₊

def Hit (ε : ℝ) (x : ℕ × ℕ) : Prop :=
  Last ε x.1 x.2 ∨ Last ε x.2 x.1

theorem apply_test {p q : ℕ} (laws : Laws) (sel : Active ε p q)
    (hit : Hit ε (p,q)) : Excluded p q ∧ Divisible p q := by
  obtain ⟨ready,⟨_,vp⟩,⟨_,vq⟩,_⟩ := sel
  apply VariableOrbitPlaneSigned.apply_test laws ready
  rcases hit with ⟨hp,hq,d,late⟩|⟨hq,hp,d,late⟩
  · exact Or.inl ⟨hp,hq,d,late,vp⟩
  exact Or.inr ⟨hq,hp,d,late,vq⟩

theorem exclude {p q : ℕ} (laws : Laws) (sel : Good ε (p,q))
    (hit : Hit ε (p,q)) : Success p q := by
  rcases sel with sel|sel
  · exact Or.inl (apply_test laws sel hit)
  exact Or.inr (apply_test laws sel (Or.symm hit))

theorem unbounded (laws : Laws) (ep : 0<ε) (left : s.Coprime M) (right : r.Coprime N)
    (m : 4 ∣ M) (l : 4 ∣ N) (a : s%4=3) (b : r%4=3) (freq : ¬ Rare M N s r (Hit ε))
    (n : ℕ) : ∃ p q : ℕ, n<p ∧ n<q ∧ p.Prime ∧ q.Prime ∧ p ≡ s [MOD M] ∧
      q ≡ r [MOD N] ∧ Success p q := by
  obtain ⟨p,q,np,nq,pr,qr,ps,qt,hit,sel⟩ :=
    escape (G:=Good ε) left right freq (VariableOrbitCancelJoint.bound ep left right m l a b) n
  exact ⟨p,q,np,nq,pr,qr,ps,qt,exclude laws sel hit⟩

#print axioms apply_test
#print axioms unbounded

end
end Proofs.Beal.VariableOrbitCancelSigned
