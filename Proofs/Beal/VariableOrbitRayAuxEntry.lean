module

public import Proofs.Beal.VariableOrbitRayAuxBranches
public import Proofs.Beal.VariableOrbitJacobiEnter
import Mathlib.Tactic

/-! # Enter the real branches after a restricted auxiliary test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxEntry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit VariableUnits
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)

open VariableOrbitRayAuxDetect (Test classes detect)
open VariableOrbitRayUnitIndex (Index)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceInteger (Entry)
open VariableAwayFields (Range)
variable [IsCyclotomicExtension {p} ℚ K]
include hz

theorem enter (h : Range p q) (odd : Odd q)
    (slope : p<q → VariableAwaySlope.Sound p q)
    {W : ℕ → ℕ} (weights : Certificate q (-1:(ZMod p)ˣ) W)
    (scalar : VariableSlope.ScalarTests p q)
    (idx : Index p K) (test : Test hz q) : Entry hz q := by
  have hl : 2<q := by obtain ⟨n,hn⟩ := odd;have := hq.out.two_le;omega
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt hl lt
    exact slope gt
  intro a b c hg he hc
  have hf := VariableOrbitJacobiEnter.slope hz h odd sound weights hg he hc
  exact VariableOrbitRayAuxBranches.real_branches hz h hl scalar
    (classes hz hl idx test) (detect hz odd test) hg he hc hf

#print axioms enter

end
end Proofs.Beal.VariableOrbitRayAuxEntry
