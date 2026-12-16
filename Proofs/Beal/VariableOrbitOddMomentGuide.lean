module

public import Proofs.Beal.VariableOrbitOddMomentSpecial
public import Proofs.Beal.VariableOrbitOddCharacter
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-! # A general criterion with only ordinary finite moments for the initial slope -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGuide
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMoment (ZeroDigit)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddReady (Cross Data Remaining)
open VariableOrbitRayReciprocity (Principal)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def Regular (p q : ℕ) [Fact q.Prime] : Prop :=
  ∀ l d : ZMod q, l ≠ 0 → l ≠ 1 → Test p (row (p%span q) l d) → ZeroDigit l d

theorem slope (lt : q<p) (hl : 2<q) (ne : (p:ZMod q) ≠ 1) (reg : Regular p q) :
    Cross p q := by
  let R := AlgebraicClosure (ZMod q)
  let _ : NeZero (p:ZMod q) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  apply VariableOrbitOddCharacter.from_readings (R:=R) lt hl
  intro l d
  exact VariableOrbitOddMomentSpecial.reduction hw lt hl d ne l (reg l d)

theorem integer (recip : Principal) (D : Data p q) (h : Remaining D)
    (ne : (p:ZMod q) ≠ 1) (reg : Regular p q) : Excluded p q :=
  VariableOrbitOddReady.apply D recip h (slope D.lt D.large ne reg)

#print axioms slope
#print axioms integer

end
end Proofs.Beal.VariableOrbitOddMomentGuide
