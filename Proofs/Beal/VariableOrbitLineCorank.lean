module

public import Proofs.Beal.VariableOrbitRoomTeichFourth
public import Proofs.Beal.VariableOrbitRoomFourth
import Mathlib.Tactic

/-! # A one-character test for the mixed class rank without preliminary order assumptions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineCorank
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCMKernel (kernel)
open VariableOrbitCMRefine (dimension)
open VariableOrbitCMLine (zero)
open VariableOrbitRoomTeichPower (value)
open VariableOrbitCMDeterminant (delta)
open VariableOrbitRankAudit (count)
open VariableAwayFields (Range)
open NumberField
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

def Test : Prop :=
  dimension q (kernel h) = Fintype.card U ∨
    (dimension q (kernel h) + 1 = Fintype.card U ∧
      ∃ χ : U →* (ZMod q)ˣ, zero (kernel h) χ ∧ value 1 (kernel h) χ ≠ 0)

theorem criterion (cop : (p:ZMod q)≠1) :
    ¬ q^2 ∣ (delta h).natAbs ↔ Test h := by
  have e (rank : dimension q (kernel h)+1 = Fintype.card U)
      (χ : U →* (ZMod q)ˣ) (hz : zero (kernel h) χ) :
      q^2 ∣ (delta h).natAbs ↔ value 1 (kernel h) χ = 0 :=
    VariableOrbitRoomTeichFourth.at_precision h cop 1 rank χ hz
  constructor
  · intro nd
    rcases (VariableOrbitCMRational.criterion h cop).mp nd with full|⟨rank,χ,hz,_⟩
    · exact .inl full
    exact .inr ⟨rank,χ,hz,(e rank χ hz).not.mp nd⟩
  rintro (full|⟨rank,χ,hz,nz⟩)
  · exact (VariableOrbitCMRational.criterion h cop).mpr (.inl full)
  exact (e rank χ hz).not.mpr nz

variable [Fact (Odd q)] (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]

theorem bound (nd : ¬ q^2 ∣ (delta h).natAbs) : count E h ≤ q :=
  VariableOrbitRankCriterion.bound E h
    (fun dv => nd ((VariableOrbitCMDeterminant.criterion E h 2).mp dv))

theorem rank (cop : (p:ZMod q)≠1) (t : Test h) : count E h ≤ q :=
  bound h E ((criterion h cop).mpr t)

#print axioms criterion
#print axioms bound
#print axioms rank

end
end Proofs.Beal.VariableOrbitLineCorank
