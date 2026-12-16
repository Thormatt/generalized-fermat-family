module

public import Proofs.Beal.VariableOrbitRayUnitFoldTest
import Mathlib.Tactic

/-! # Interface for prime conductor real indices in the Linux verification -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayIndexLinux
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)

def PrimeIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K]
      [IsCyclotomicExtension {p} ℚ K], VariableOrbitRayUnitIndex.Index p K

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
include hz

theorem both (idx : PrimeIndex) (large : 5≤p) (ne : q≠p) (hl : 2<q)
    (d : DigitData p q) {L : ZMod p → ZMod q} {c : ZMod q} (dual : Dual (vector d) L c) :
    NormClasses q K ∧ UnitDetection q K :=
  VariableOrbitRayUnitFoldTest.both hz ne hl d dual (idx p large K)

#print axioms both

end
end Proofs.Beal.VariableOrbitRayIndexLinux
