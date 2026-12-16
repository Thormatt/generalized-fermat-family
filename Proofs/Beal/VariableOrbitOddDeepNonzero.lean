module

public import Proofs.Beal.VariableOrbitOddDeepPair
import Mathlib.Tactic

/-! # A necessary harmonic obstruction for the full family of ordinary cuts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepNonzero
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepHarmonic
theorem vanish (hl : 3<q) {l a : F} (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (cuts : ∀ t : F, t≠0 → ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:F)=t ∧
      (h:F)*a + ∑ n ∈ Ico 1 q, (-(l^n)*(n:F)⁻¹)*
        ((↑((n*h+q-1)/q : ℕ) : F) - (1-l^((n*h+q-1)/q))/(1-l)) = 0) :
    Harmonic q = 0 :=
  VariableOrbitOddDeepPair.paired hl nl ne nm
    (VariableOrbitOddDeepTransform.transform hl nl ne cuts)

#print axioms vanish

end
end Proofs.Beal.VariableOrbitOddDeepNonzero
