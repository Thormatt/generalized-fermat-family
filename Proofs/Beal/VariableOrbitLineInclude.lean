module

public import Proofs.Beal.VariableOrbitLineJet
public import Proofs.Beal.VariableOrbitRoomPolynomial
import Mathlib.Tactic

/-! # Persistence of a nontrivial projected class over residue extensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineInclude
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open NumberField VariableAmbient VariableCover
open VariableAwayFields (z xi)
open VariableExclusion (powerClass)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRoomImages (space)
open VariableOrbitRoomProject (project)
open VariableOrbitRoomKernel (baseMap)
open VariableOrbitRankRadical (localMap)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRoomJet (value)
open Polynomial

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (hw : IsPrimitiveRoot w p) (i : K →+* M)

omit [Algebra (ZMod q) K] in
theorem base (u : Eˣ) (F : ℤ[X]) (evaluation : (u:E) = aeval (z E h * xi E h) F)
    (live : ¬ ∃ b : T q K, b^q = value p q F w) :
    baseMap E h hw (powerClass q (project E h u)) 1 ≠ 1 := by
  intro zro
  let v := Units.map (small E h hw 1).toMonoidHom (project E h u)
  have eq : powerClass q v = 1 := zro
  obtain ⟨b,hb⟩ := (VariableDetection.trivial_iff _ _).mp eq
  have val : (v : T q K) = value p q F w :=
    VariableOrbitRoomPolynomial.value E h hw u F evaluation
  exact live ⟨b,hb.symm.trans val⟩

theorem visible (odd : Odd q) (u : Eˣ) (F : ℤ[X])
    (evaluation : (u:E) = aeval (z E h * xi E h) F) (virt : Virtual q (powerClass q u))
    (live : ¬ ∃ b : T q K, b^q = value p q F w) :
    ∃ c ∈ space E h, localMap E h hw i c ≠ 1 := by
  have mem := VariableOrbitRoomProject.mem E h u virt
  refine ⟨_,mem,fun kill => base E h hw u F evaluation live ?_⟩
  exact congrFun ((VariableOrbitRoomKernel.kernel E h hw i odd mem).mp kill) 1

#print axioms base
#print axioms visible

end
end Proofs.Beal.VariableOrbitLineInclude
