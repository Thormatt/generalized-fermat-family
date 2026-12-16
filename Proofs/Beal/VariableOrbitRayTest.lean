module

public import Proofs.Beal.VariableOrbitRayBranch
import Mathlib.Tactic

/-! # The split prime-field test in terms of the branch shift

At a nonzero shift the resultant is the shift times the first
coordinate. At a zero shift it is the sum of all the coordinates.
Thus only the axis with zero shift fails this particular test.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTest
open VariableCusp (Branch)
open VariableCharacter (resultant shift)
open VariableWitt (ρ)
open VariableAwayFields (Range)
open VariableSplitWitt (disk Shift TestAt)
open VariableOrbitRayBranch (B S nonzero sum_axis sum_infinity formula scale_ne)
open VariableOrbitRayAxis (ray)
noncomputable section
set_option maxHeartbeats 950000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {w v : ZMod q}

theorem reduced (s b n : ZMod q) (hs : s≠0) : resultant q s b n=s*b := by
  rw [resultant,ZMod.pow_card,ZMod.pow_card_sub_one_eq_one hs,mul_one,add_sub_cancel_right]

theorem zero (b n : ZMod q) : resultant q 0 b n=n := by
  rw [resultant,ZMod.pow_card,zero_mul,zero_add,
    zero_pow (show q-1≠0 by have := hq.out.two_le;omega),mul_zero,sub_zero]

variable (h : Range p q) (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p)

abbrev s := shift q (ρ q _ (disk h br odd hw).E)

theorem ratio (hv : IsPrimitiveRoot v p) :
    B h br odd hw / B h br odd hv = ray w/ray v := by
  rw [formula,formula,mul_div_mul_left _ _ (scale_ne h br odd)]

theorem raw : TestAt h br odd hw ↔
    resultant q (s h br odd hw) (B h br odd hw) (S h br odd hw) ≠ 0 := Iff.rfl

theorem test (hs : Shift h br odd hw) : TestAt h br odd hw := by
  rw [raw,reduced _ _ _ hs]
  exact mul_ne_zero hs (nonzero h br odd hw)

theorem axis : TestAt h .axis odd hw ↔ Shift h .axis odd hw := by
  refine ⟨fun t => ?_,test h .axis odd hw⟩
  rw [raw] at t
  intro hs
  change s h .axis odd hw=0 at hs
  rw [hs,zero,sum_axis] at t
  exact t rfl

theorem infinity (off : br ≠ .axis) : TestAt h br odd hw := by
  by_cases hs : s h br odd hw=0
  · rw [raw,hs,zero,sum_infinity h br odd hw off]
    exact nonzero h br odd hw
  · exact test h br odd hw hs

theorem iff_result : TestAt h br odd hw ↔ Shift h br odd hw ∨ br ≠ .axis := by
  refine ⟨fun t => ?_,fun a => a.elim (test h br odd hw) (infinity h br odd hw)⟩
  by_cases e : br = .axis
  · subst br
    exact Or.inl ((axis h odd hw).mp t)
  · exact Or.inr e

#print axioms ratio
#print axioms test
#print axioms axis
#print axioms infinity
#print axioms iff_result
end
end Proofs.Beal.VariableOrbitRayTest
