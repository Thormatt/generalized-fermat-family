module

public import Proofs.Beal.VariableOrbitOddMomentSingular
public import Proofs.Beal.VariableOrbitOddMomentGuide
import Mathlib.Tactic

/-! # The ordinary moment criterion with no excluded residue of p -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentAdaptive
open VariableOrbitOddMoment VariableOrbitOddMomentPower
open VariableOrbitOddMomentLinear VariableOrbitOddMomentSpecial
open VariableOrbitOddMomentGuide (Regular)
open VariableOrbitOddReady (Cross Data Remaining)
open VariableOrbitRayReciprocity (Principal)
open VariableMultiples (Excluded)
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

section
variable {R : Type*} [Field R] [Algebra (ZMod q) R]
    {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p) (hl : 2<q) (d : ZMod q)

include hw lt hl in
theorem reduction (l : ZMod q)
    (regular : ∀ (_ : l≠0) (_ : l≠1), Test p
      (VariableOrbitOddMomentCarry.row (p % VariableOrbitOddMomentCarry.span q) l d) → ZeroDigit l d) :
    Target R p l d := by
  by_cases h : l=0
  · subst l
    refine ⟨pair p d,zero_reads lt d,fun power => ?_⟩
    exact ⟨zero_test lt d (VariableOrbitOddMomentPower.test hw lt power),Or.inl rfl⟩
  by_cases u : l=1
  · subst l
    refine ⟨_,one_reads lt d,fun power => ?_⟩
    exact ⟨VariableOrbitOddMomentSingular.singular lt hl d (VariableOrbitOddMomentLabel.test
      (VariableOrbitOddMomentPower.test hw lt power)),Or.inr (Or.inl rfl)⟩
  have pa := (Nat.mod_modEq p (VariableOrbitOddMomentCarry.span q)).symm
  refine ⟨_,VariableOrbitOddMomentCarry.reads lt h u d pa,fun power => ?_⟩
  exact regular h u (VariableOrbitOddMomentPower.test hw lt power)

end

theorem slope (lt : q<p) (hl : 2<q) (reg : Regular p q) :
    Cross p q := by
  let R := AlgebraicClosure (ZMod q)
  let _ : NeZero (p:ZMod q) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  apply VariableOrbitOddCharacter.from_readings (R:=R) lt hl
  intro l d
  exact reduction hw lt hl d l (reg l d)

theorem integer (recip : Principal) (D : Data p q) (h : Remaining D)
    (reg : Regular p q) : Excluded p q :=
  VariableOrbitOddReady.apply D recip h (slope D.lt D.large reg)

#print axioms reduction
#print axioms slope
#print axioms integer

end
end Proofs.Beal.VariableOrbitOddMomentAdaptive
