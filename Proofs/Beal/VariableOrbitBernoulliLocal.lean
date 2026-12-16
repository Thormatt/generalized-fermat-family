module

public import Proofs.Beal.VariableOrbitBernoulliTransfer
public import Proofs.Beal.VariableOrbitFilteredSieve
import Mathlib.Tactic

/-! # Exact local hypotheses beside the special value for either ordering -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliLocal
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

def Axis (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ y : ZMod p, score q (orderOf (q:ZMod p)) y≠0

theorem odd_order (ax : Axis p q) : Odd d₀ := by
  obtain ⟨y,ok⟩ := ax
  exact Nat.not_even_iff_odd.mp fun ev => ok (VariableOrbitJacobiAxisFold.even ev y)

variable (h : VariableAwayFields.Range p q) (odd : Odd q)

theorem pass : Pass p q ↔ ¬ (q:ℤ)∣(B p q).num ∧ Axis p q ∧
    (d₀<q → (7≤p → 2*d₀≠p-1) → Visible h odd) := by
  rw [VariableOrbitUniversalLocal.reduced h odd,single h.odd h.ne.symm odd]
  rfl

theorem criterion (size : 5≤p) : Tests p q ↔
    (p<q → VariableAwaySlope.Sound p q) ∧ Exceptional p q ∧ ¬ (q:ℤ)∣(B p q).num ∧
    Axis p q ∧ (d₀<q → (7≤p → 2*d₀≠p-1) → Visible h odd) := by
  rw [VariableOrbitUniversalFamily.criterion,←pass h odd]
  exact ⟨fun t => ⟨t.slope,t.exceptional,t.gcd⟩,fun t =>
    ⟨size,h,odd,t.1,t.2.1,t.2.2⟩⟩

theorem necessary (t : Tests p q) : ¬ (q:ℤ)∣(B p q).num :=
  (single t.common.range.odd t.common.range.ne.symm t.common.odd).mpr
    ⟨t.weights,t.common.digits,fun _ => t.common.table⟩

#print axioms odd_order
#print axioms pass
#print axioms criterion
#print axioms necessary

end
end Proofs.Beal.VariableOrbitBernoulliLocal
