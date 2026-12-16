module

public import Proofs.Beal.VariableOrbitRankInfinityVisibleRow
public import Proofs.Beal.VariableOrbitUniversalReal
public import Proofs.Beal.VariableOrbitBernoulliReal
import Mathlib.Tactic

/-! # One real Bernoulli row gives axis and infinity visibility -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityDual
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

open VariableFoldedMatrix VariableCusp
open VariableOrbitRankInfinityTest (Test)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableSplitWitt (Shift)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (big : 32<p) (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)

include h odd hw big degree size

theorem test {D : DigitData p q} {L : ZMod p → ZMod q} {c : ZMod q}
    (dual : Dual (vector D) L c) (o : Bool) : Test q o w := by
  have full := VariableOrbitRayShiftDual.full (p:=p) (q:=q) (by
    rw [VariableOrbitRayShiftDual.square_order degree,size])
  exact VariableOrbitRankInfinityVisibleRow.test odd hw h.ne.symm big full dual o

variable (cop : (p:ZMod q)≠1)
    (dvd : VariableOrbitBernoulliFinite.row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
include cop dvd

theorem both : Shift h .axis odd hw ∧ ∀ o : Bool, Test q o w := by
  obtain ⟨D,L,c,dual⟩ := (VariableOrbitUniversalReal.criterion h.ne.symm h.odd cop odd).mpr
    (by rw [VariableOrbitBernoulliReal.real h.ne.symm]; exact dvd)
  exact ⟨VariableOrbitRayShiftDual.of_degree h .axis odd hw (by omega) degree size dual,
    test h odd hw big degree size dual⟩

theorem axis : Shift h .axis odd hw := (both h odd hw big degree size cop dvd).1

theorem row (o : Bool) : Test q o w := (both h odd hw big degree size cop dvd).2 o

#print axioms test
#print axioms both
#print axioms axis
#print axioms row

end
end Proofs.Beal.VariableOrbitRankInfinityDual
