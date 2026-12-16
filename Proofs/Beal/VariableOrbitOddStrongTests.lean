module

public import Proofs.Beal.VariableOrbitOddStrongCross
public import Proofs.Beal.VariableOrbitOddMomentUniform
import Mathlib.Tactic

/-! # A digit test independent of the power equation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongTests
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentNonzero (Ordinary terminal)
open VariableOrbitOddMomentSpecial (Target)
open VariableOrbitOddCharacter (Test)
open VariableOrbitOddStrongLocal (Good)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {R : Type*} [Field R] [Algebra (ZMod q) R]

theorem boundary {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p) (hl : 2<q)
    (ordinary : Ordinary p q) (l d : ZMod q) : Target R p l d := by
  by_cases minus : l= -1
  · subst l
    exact terminal hw lt hl d
  refine VariableOrbitOddMomentAdaptive.reduction hw lt hl d l ?_
  exact fun nl ne t => (ordinary l d nl ne minus t).elim

theorem all {w : R} (hw : IsPrimitiveRoot w p) (lt : q<p) (hl : 2<q)
    (qs : q=3 ∨ q=5 ∨ q=7) (l d : ZMod q) : Target R p l d := by
  rcases qs with rfl|qs
  · exact boundary hw lt hl (VariableOrbitOddMomentEveryThree.ordinary p) l d
  by_cases bd : p%q=1 ∨ p%q=q-1
  · exact boundary hw lt hl (fun _ _ => VariableOrbitOddMomentGridUse.ordinary qs lt bd) l d
  rcases qs with rfl|rfl
  · exact VariableOrbitOddMomentFive.test hw lt (by omega) (by omega) l d
  exact VariableOrbitOddMomentSeven.test hw lt (by omega) (by omega) l d

theorem tag (hl : 2<q) (hi : q≤7) : q=3 ∨ q=5 ∨ q=7 := by
  have h := hq.out
  interval_cases q <;> norm_num at *

theorem test (lt : q<p) (hl : 2<q) (hi : q≤7) : Test (AlgebraicClosure (ZMod q)) p q := by
  let R := AlgebraicClosure (ZMod q)
  let _ : NeZero (p:ZMod q) := ⟨VariableOrbitOddMomentLinear.p_ne lt⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R p
  have qs := tag hl hi
  intro l d f
  obtain ⟨F,read,g⟩ := all hw lt hl qs l d
  exact g (f F read)

theorem cross (lt : q<p) (hl : 2<q) (hi : q≤7)
    {a b : ℤ} (cop : IsCoprime a b) (sum : a^p+b^p≠0) (good : Good p q a b) :
    VariableSlope.crossDifference q a b = 0 :=
  VariableOrbitOddStrongCross.cross lt hl (test lt hl hi) cop sum good

#print axioms all
#print axioms test
#print axioms cross

end
end Proofs.Beal.VariableOrbitOddStrongTests
