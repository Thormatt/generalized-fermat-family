module

public import Proofs.Beal.VariableOrbitRankInfinityOrbit
public import Proofs.Beal.VariableOrbitRankInfinitySpecialize
public import Proofs.Beal.VariableOrbitRankNegativeRead
public import Proofs.Beal.VariableOrbitRankShiftDepth
import Mathlib.Tactic

/-! # Simultaneous reduction of the four permuted quadruples -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityOffset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableWitt
open VariableAmbient hiding J Z
open VariableAwayAssembly (embed)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankInfinityOrbit (X Y Z V)
open VariableOrbitRankProduct (δ)
open VariableOrbitRankInfinityFour (Point Four)
open VariableOrbitRayOrbitSum (primitive phase)
open VariableOrbitRayTraceBranch (small)
open VariableSplitLocal (Disk)
open VariableOrbitRankPoint (profile)
open VariableOrbitRankDigit (push digit)
open VariableOrbitWittInclude (ext)
open VariableSplitSamples (Solves)
open VariableCusp (Reads)
open Finset
open VariableOrbitRayTame (gal)
open VariableOrbitRankNegativePlaces (Fiber f branch char)
open VariableOrbitRankNegativeData (data specialize)
open VariableOrbitRankNegativeRead (read)
open VariableOrbitRankInfinityGlobal (source)
open VariableOrbitRankQuotient (proj ModOut)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    (o : Bool) (r : Fin 4)
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (VariableAwayAssembly.f E h hw) (embed E h hv)
set_option maxHeartbeats 5800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 260000

theorem reduced :
    Red π ι (φ (X o r v)) (X o r (w^q)) ∧ Red π ι (φ (Y o r v)) (Y o r (w^q)) ∧
    Red π ι (φ (Z o r v)) (Z o r (w^q)) ∧ Red π ι (φ (V o r v)) (V o r (w^q)) := by
  obtain ⟨a,b,c,d⟩ := VariableOrbitRankInfinityWitt.labels E h hv hw o
  fin_cases r
  · exact ⟨a,b,c,d⟩
  · exact ⟨b,a,d,c⟩
  · exact ⟨c,d,a,b⟩
  · exact ⟨d,c,b,a⟩

omit [Finite K] [CharP K q] in
include h hw in
theorem offset : ∃ t : (ZMod p)ˣ, (phase w (t:ZMod p))^q = w :=
  VariableOrbitRankShiftDepth.offset h hw

#print axioms reduced
#print axioms offset

end
end Proofs.Beal.VariableOrbitRankInfinityOffset
