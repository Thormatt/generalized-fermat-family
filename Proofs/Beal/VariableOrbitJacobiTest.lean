module

public import Proofs.Beal.VariableOrbitJacobiWeights
public import Proofs.Beal.VariableOrbitJacobiCheck
import Mathlib.Tactic

/-! # Verify every coefficient at conductor 241 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiTest
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobiInterface VariableOrbitJacobiCheck VariableOrbitJacobiWeights
open VariableOrbitRaySlopeCharacter (ninetyOne)
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

theorem all_rows : VariableOrbitJacobiCheck.all (check 241 2359873 91 weights) 240 := by
  decide +kernel

local instance : Fact (Nat.Prime 241) := ⟨by decide⟩

theorem verified : Certificate 2359873 ninetyOne weights :=
  sound ninetyOne weights all_rows

#print axioms all_rows
#print axioms verified

end
end Proofs.Beal.VariableOrbitJacobiTest
