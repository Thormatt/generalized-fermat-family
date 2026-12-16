module

public import Proofs.Beal.VariableOrbitOddMomentNonzero

/-! # Unrestricted first slope at the right prime three -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentEveryThree
open VariableOrbitOddMomentNonzero
open VariableOrbitOddReady (Cross)
noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem ordinary (p : ℕ) : Ordinary p 3 := by
  have h : ∀ l : ZMod 3, l≠0 → l≠1 → l= -1 := by decide +kernel
  exact fun l _ nl ne nex => False.elim (nex (h l nl ne))

theorem slope {p : ℕ} [Fact p.Prime] (lt : 3<p) : Cross p 3 :=
  initial lt (by decide) (ordinary p)

#print axioms ordinary
#print axioms slope

end
end Proofs.Beal.VariableOrbitOddMomentEveryThree
