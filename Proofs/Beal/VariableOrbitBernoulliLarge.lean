module

public import Proofs.Beal.VariableOrbitBernoulliLocal
import Mathlib.Tactic

/-! # The remaining trace test at large conductors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliLarge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCompositeFamily (Tests)
open VariableOrbitBernoulliNumerator (B single)
open VariableOrbitFilteredSieve (Exceptional)
open VariableOrbitUniversalTrace (Pass)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
open VariableOrbitSafeTrace (moment)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "d₀" => orderOf (q:ZMod p)
open VariableOrbitBernoulliLocal (Axis odd_order)

variable (large : 7≤q) (lt : q<p)
include large lt

theorem criterion (long : Odd d₀ → q ≤ d₀) :
    Tests p q ↔ Exceptional p q ∧ ¬ (q:ℤ)∣(B p q).num ∧ Axis p q := by
  have h : VariableAwayFields.Range p q := ⟨lt.ne,by omega⟩
  have o := hq.out.odd_of_ne_two (by omega)
  rw [VariableOrbitBernoulliLocal.criterion h o (by omega)]
  exact ⟨fun t => ⟨t.2.1,t.2.2.1,t.2.2.2.1⟩,fun t =>
    ⟨fun l => (lt.asymm l).elim,t.1,t.2.1,t.2.2,fun l => ((long (odd_order t.2.2)).not_gt l).elim⟩⟩

theorem geometric (size : q^(q-2)≤(q-1)*p) :
    Tests p q ↔ Exceptional p q ∧ ¬ (q:ℤ)∣(B p q).num ∧ Axis p q := by
  have h : VariableAwayFields.Range p q := ⟨lt.ne,by omega⟩
  have o := hq.out.odd_of_ne_two (by omega)
  rw [VariableOrbitBernoulliLocal.criterion h o (by omega)]
  refine ⟨fun t => ⟨t.2.1,t.2.2.1,t.2.2.2.1⟩,fun t =>
    ⟨fun l => (lt.asymm l).elim,t.1,t.2.1,t.2.2,?_⟩⟩
  intro _ _ br w hw
  exact VariableOrbitRayShiftLarge.geometric h br o hw (odd_order t.2.2) lt.le size

theorem axis (mod : p%4=3) (tr : moment p q≠0) :
    Axis p q ↔ legendreSym q (-(p:ℤ))=1 := by
  have o := hq.out.odd_of_ne_two (by omega)
  have ro : Odd (p/2) := ⟨p/4,by omega⟩
  rw [←VariableOrbitGeneralTrace.symbol (show p=2*(p/2)+1 by omega) ro lt o]
  exact ⟨odd_order,fun od => VariableOrbitTraceLocal.nonzero large mod od tr⟩

theorem symbol (size : q^(q-2)≤(q-1)*p) (mod : p%4=3) (tr : moment p q≠0) :
    Tests p q ↔ Exceptional p q ∧ ¬ (q:ℤ)∣(B p q).num ∧ legendreSym q (-(p:ℤ))=1 := by
  rw [geometric large lt size,axis large lt mod tr]

#print axioms criterion
#print axioms geometric
#print axioms axis
#print axioms symbol

end
end Proofs.Beal.VariableOrbitBernoulliLarge
