module

public import Proofs.Beal.VariableOrbitSweepVisibility
import Mathlib.Tactic

/-! # One polynomial for all three visibility conditions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalShift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial VariableCusp VariableSplitWitt
open VariableOrbitSweepVisibility (weight exponent cleared)
open VariableOrbitRayShiftScalar (scalar scalar_eq)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] [CharP K q]
local notation "Q" => ZMod q

def row (p q : ℕ) (br : Branch) : (ZMod q)[X] :=
  (∑ i ∈ Ico 1 q, C (weight q br i : ZMod q)*X^exponent q br i) +
    C (scalar p q br:ZMod q)*(1-X^(2*q))

def S (p q : ℕ) : (ZMod q)[X] :=
  row p q .axis * row p q .unramified * row p q .ramified

omit hp [CharP K q] in
theorem evaluate (br : Branch) (w : K) :
    eval w ((row p q br).map (algebraMap Q K)) = cleared p q br w := by
  simp only [row,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,
    Polynomial.map_sum,map_intCast (algebraMap Q K),eval_add,eval_mul,eval_sub,eval_pow,eval_one,eval_X,
    eval_C,eval_finsetSum,cleared]

variable [Finite K] (h : VariableAwayFields.Range p q) (odd : Odd q) {w : K}
  (hw : IsPrimitiveRoot w p)

theorem branch (br : Branch) :
    eval w ((row p q br).map (algebraMap Q K)) ≠ 0 ↔ Shift h br odd hw := by
  rw [evaluate,Ne]
  apply not_iff_not.mp
  rw [not_not]
  by_cases e : br=.axis
  · subst br
    rw [VariableOrbitSweepVisibility.axis,VariableOrbitRayShiftFold.axis_iff h odd hw]
  rw [VariableOrbitSweepVisibility.other p q w br e,scalar_eq h odd br,
    VariableOrbitRayShiftInfinity.test h odd hw br e]

theorem every :
    eval w ((S p q).map (algebraMap Q K)) ≠ 0 ↔ ∀ br, Shift h br odd hw := by
  rw [S,Polynomial.map_mul,Polynomial.map_mul,eval_mul,eval_mul,mul_ne_zero_iff,
    mul_ne_zero_iff,branch h odd hw,branch h odd hw,branch h odd hw]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ br
    cases br <;> assumption
  exact fun t => ⟨⟨t _,t _⟩,t _⟩

#print axioms evaluate
#print axioms branch
#print axioms every

end
end Proofs.Beal.VariableOrbitUniversalShift
