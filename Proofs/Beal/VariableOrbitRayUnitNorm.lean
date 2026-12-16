module

public import Proofs.Beal.VariableOrbitRayUnitTransfer
import Mathlib.Tactic

/-! # Real norm classes and unit detection from a single embedded test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitNorm
open NumberField VariableRealFactor VariableRealUnit VariableUnits
open VariableOrbitRayUnitIndex (Index)
open VariableOrbitRayUnitTransfer (Test real_class of_independent)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z p) (hl : 2 < q) (idx : Index p K)

include hz hl idx

theorem norm_of_independent
    (ind : ∀ e : Word p q, (∃ w : (O K)ˣ, unitWord hz e = w^q) → e = 0) :
    NormClasses q K :=
  NormClasses.of_real (hq.out.coprime_iff_not_dvd.mpr (of_independent hz hl idx ind))

theorem coprime (test : Test q hz) : q.Coprime (classNumber (F K)) :=
  hq.out.coprime_iff_not_dvd.mpr (real_class hz hl idx test)

theorem norm (test : Test q hz) : NormClasses q K :=
  NormClasses.of_real (coprime hz hl idx test)

/-- The same finite congruence test gives both real-field hypotheses. -/
theorem both (test : Test q hz) : NormClasses q K ∧ UnitDetection q K :=
  ⟨norm hz hl idx test,unit_detection_of_embed hz hl test⟩

#print axioms norm_of_independent
#print axioms coprime
#print axioms norm
#print axioms both

end
end Proofs.Beal.VariableOrbitRayUnitNorm
