module

public import Proofs.Beal.VariableOrbitOddMomentTerminal
public import Proofs.Beal.VariableOrbitOddMomentAdaptive
import Mathlib.Tactic

/-! # The geometric digit closes the last exceptional unit slope -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentNonzero
open VariableOrbitOddMoment VariableOrbitOddMomentPower VariableOrbitOddMomentSpecial
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddReady (Cross)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Ordinary (p q : ℕ) [Fact q.Prime] : Prop :=
  ∀ l d : ZMod q, l≠0 → l≠1 → l≠ -1 → ¬Test p (row (p%span q) l d)

theorem terminal {R : Type*} [Field R] [Algebra (ZMod q) R]
    {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p) (hl : 2<q) (d : ZMod q) :
    Target R p (-1) d := by
  refine ⟨_,VariableOrbitOddMomentTerminal.reads d lt hl,fun power => ?_⟩
  exact ⟨VariableOrbitOddMomentPrimary.kill d lt hl (VariableOrbitOddMomentLabel.test
    (VariableOrbitOddMomentPower.test hw lt power)),Or.inr (Or.inr rfl)⟩

theorem initial (lt : q<p) (hl : 2<q) (ordinary : Ordinary p q) : Cross p q := by
  let R := AlgebraicClosure (ZMod q)
  let _ : NeZero (p:ZMod q) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  apply VariableOrbitOddCharacter.from_readings (R:=R) lt hl
  intro l d
  by_cases minus : l= -1
  · subst l
    exact terminal hw lt hl d
  · refine VariableOrbitOddMomentAdaptive.reduction hw lt hl d l ?_
    exact fun nl ne t => (ordinary l d nl ne minus t).elim

#print axioms terminal
#print axioms initial

end
end Proofs.Beal.VariableOrbitOddMomentNonzero
