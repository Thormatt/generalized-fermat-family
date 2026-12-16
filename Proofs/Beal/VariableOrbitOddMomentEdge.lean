module

public import Proofs.Beal.VariableOrbitOddMomentEveryThree

/-! # All three exceptional residues handled before the ordinary test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentEdge
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddReady (Cross Data Remaining)
open VariableOrbitRayReciprocity (Principal)
open VariableMultiples (Excluded)
noncomputable section

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem slope (lt : q<p) (hl : 2<q)
    (ordinary : ∀ l d : ZMod q, l≠0 → l≠1 → l≠ -1 → ¬Test p (row (p%span q) l d)) :
    Cross p q :=
  VariableOrbitOddMomentNonzero.initial lt hl ordinary

theorem integer (recip : Principal) (D : Data p q) (h : Remaining D)
    (ordinary : ∀ l d : ZMod q, l≠0 → l≠1 → l≠ -1 → ¬Test p (row (p%span q) l d)) :
    Excluded p q :=
  VariableOrbitOddReady.apply D recip h (slope D.lt D.large ordinary)

#print axioms slope
#print axioms integer

end
end Proofs.Beal.VariableOrbitOddMomentEdge
