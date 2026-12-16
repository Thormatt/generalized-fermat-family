module

public import Proofs.Beal.VariableOrbitRoomCapacity
public import Proofs.Beal.VariableOrbitCMDeterminant
import Mathlib.Tactic

/-! # The fourth determinant digit and the seven-dimensional threshold -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFourth
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open NumberField
open VariableOrbitRankAudit (count)
open VariableOrbitCMDeterminant (delta)
open VariableOrbitRoomCapacity (Limit)
open VariableOrbitRayAuxArtin (Laws)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)

theorem bound (fourth : ¬q^4 ∣ (delta h).natAbs) : count E h ≤ q^3 :=
  VariableOrbitRankCriterion.threshold E h (r:=3)
    (fun dv => fourth ((VariableOrbitCMDeterminant.criterion E h 4).mp dv))

theorem limit (laws : Laws) (fourth : ¬q^4 ∣ (delta h).natAbs) : Limit E h :=
  VariableOrbitRoomCapacity.of_count E h laws (bound E h fourth)

#print axioms bound
#print axioms limit

end
end Proofs.Beal.VariableOrbitRoomFourth
