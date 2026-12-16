module

public import Proofs.Beal.VariableOrbitJacobiLinear
public import Proofs.Beal.VariableOrbitSweepDual
public import Proofs.Beal.VariableOrbitUniversalReal
public import Proofs.Beal.VariableOrbitBernoulliReal
import Mathlib.Tactic

/-! # The base and real rows for conductor 791 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenBase
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)

scoped instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
scoped instance p113 : Fact (Nat.Prime 113) := ⟨by decide⟩
scoped instance odd113 : Fact (Odd 113) := ⟨⟨56,rfl⟩⟩

def weights (i : ℕ) : ℕ := [0,81,97,97,16,16,32][i]?.getD 0

theorem base : Certificate 113 (-1:(ZMod 7)ˣ) weights :=
  VariableOrbitJacobiLinear.sound _ _ (by decide +kernel)

/-- The binomial and inverse tables and the three dual coefficients use
the radix convention of attempts/beal/sweep/dual.py with inputs 7 and 113. -/
def cert : VariableOrbitSweepDual.Cert :=
  ⟨1452474530903261439066161711777,
   0x9d7a212f75d0e39d56a78e959f6e1bc76cbdb32ad29ebf1acfdfed6bbfc7a0454da4ab742524ccb4d02356b0a867831dfb40,
   0x12cb4499df4, 0x581062, 38⟩

theorem dual : VariableOrbitSweepDual.check 7 113 cert = true := by decide +kernel

theorem real : row 7 113 (113-1) ∣ P 7 113 := by
  have neq : (7:ℕ) ≠ 113 := by decide
  rw [←VariableOrbitBernoulliReal.real neq]
  exact (VariableOrbitUniversalReal.criterion neq (by decide) (by decide) odd113.out).mp
    (VariableOrbitSweepDual.sound cert dual)

#print axioms base
#print axioms dual
#print axioms real

end
end Proofs.Beal.VariableOrbitTwinSevenBase
