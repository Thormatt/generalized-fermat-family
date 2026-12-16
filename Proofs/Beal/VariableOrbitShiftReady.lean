module

public import Proofs.Beal.VariableOrbitRayAuxArtin
public import Proofs.Beal.VariableOrbitCompositeKill
public import Proofs.Beal.VariableOrbitJacobiInfinity
import Mathlib.Tactic

/-! # Ray inputs independent of the ordinary axis score

The given signed inverse and mixed table furnish the degree conditions
on every branch. In odd residue degree the same inverse detects both
infinity profiles.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftReady
open NumberField
open VariableCusp (Branch)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceSolves (Inputs)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitCompositeKill (Table)
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 8500

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (hw : IsPrimitiveRoot w p) {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {L : ℕ → ℕ}

include hw in
theorem inputs (laws : Laws) (degree : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (weights : Certificate q (-1:(ZMod p)ˣ) L) (table : Table h.ne.symm) (t : Branch) :
    Inputs E h hv t hw gen :=
  VariableOrbitRaySmallCriterion.inputs E h hv t hw gen
    (VariableOrbitArtinEarly.early E h hw degree hv t gen laws.artin laws.detect weights)
    (VariableOrbitRaySmallSplit.clear E h hv t hw gen weights
      (fun _ _ lo hi => VariableOrbitCompositeKill.clear E h hw degree hv t gen
        laws.artin laws.detect table lo hi))

include h hw in
omit [CharP K q] [Fact (Odd q)] in
theorem nonaxis (odd : Odd q) (degree : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (deg : Odd (Module.finrank (ZMod q) K)) (weights : Certificate q (-1:(ZMod p)ˣ) L)
    {t : Branch} (ne : t ≠ .axis) :
    ¬ VariableOrbitRayObstruction.Relations (p:=p)
      (VariableOrbitRayTraceScale.profile q t w) := by
  have live := VariableOrbitJacobiInfinity.conjugation h.odd odd deg degree weights
  have fail := (VariableOrbitRayOddUnrestricted.iff_nonzero hw h.ne.symm).mpr live
  cases t with
  | axis => exact (ne rfl).elim
  | unramified | ramified => exact fail

#print axioms inputs
#print axioms nonaxis

end
end Proofs.Beal.VariableOrbitShiftReady
