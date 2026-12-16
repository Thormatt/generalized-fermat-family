module

public import Proofs.Beal.VariableOrbitLineInclude
import Mathlib.Tactic

/-! # A visible virtual class from a single weighted Jacobi derivative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineTable
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial NumberField
open VariableAwayFields (z xi z_primitive xi_primitive mapPair mapPair_product)
open VariableExclusion (powerClass)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRoomImages (space)
open VariableOrbitRankRadical (localMap)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomRoot (twist)
open VariableOrbitRoomDifference (score)
open scoped VariableOrbitUnits
set_option synthInstance.maxHeartbeats 190000

variable {p q ℓ : ℕ} [Fact p.Prime] [Fact q.Prime] [hl : Fact ℓ.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (hw : IsPrimitiveRoot w p) (i : K →+* M)

local notation "L" => VariableOrbitUnits.E (p*q)

/-- Move the principal ideal identity to the chosen cyclotomic model
using the embedding matching both prescribed roots. -/
theorem witness (t : Table (p*q) q ℓ) :
    ∃ u : Eˣ, (u:E) = aeval (z E h * xi E h) (twist p q t.F) ∧
      Virtual q (powerClass q u) := by
  let _ := IsCyclotomicExtension.Rat.isCMField L (S:={p*q}) ⟨p*q,rfl,t.large⟩
  let f := mapPair L h (z_primitive L h) (xi_primitive L h) (z_primitive E h) (xi_primitive E h)
  have prod : f (z L h * xi L h) = z E h * xi E h := mapPair_product ..
  let _ : Algebra L E := f.toAlgebra
  let j := algebraMap (𝓞 L) (𝓞 E)
  let x := VariableOrbitJacobi.A t.coeff t.weight
  have nx : x ≠ 0 := VariableOrbitJacobi.nonzero t.coeff t.weight (by have := t.large; omega)
    t.correlation t.cop hl.out.ne_zero
  obtain ⟨I,eq⟩ := VariableOrbitJacobiVirtual.ideal_power t.coeff t.weight
    (fun a => t.support a = true) (by have := t.large; omega) t.correlation t.cop
    t.prim t.tame t.lookup t.opposite t.rows
  have nj : j x ≠ 0 := (map_ne_zero_iff j (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 E))).mpr nx
  have mapped : Ideal.span {j x} = (I.map j)^q := by
    rw [←Ideal.map_pow,←eq,Ideal.map_span,Set.image_singleton]
  refine ⟨VariableOrbitRoomIdeal.unit _ nj,?_,VariableOrbitRoomIdeal.virtual nj mapped⟩
  change f (x:L) = _
  have ev : (x:L) = aeval (z L h * xi L h) (twist p q t.F) :=
    (VariableOrbitRoomJacobi.evaluate t.coeff t.weight).symm.trans
      (VariableOrbitRoomRoot.value h t.F).symm
  rw [ev]
  refine (VariableOrbitRoomEval.eval_map f (twist p q t.F) (z L h * xi L h)).trans ?_
  rw [prod]

theorem visible (odd : Odd q) (t : Table (p*q) q ℓ)
    {n : ℕ} (ev : Even (n+1)) (low : n+3≤q) (live : score t n w ≠ 0) :
    ∃ c ∈ space E h, localMap E h hw i c ≠ 1 := by
  obtain ⟨u,val,virt⟩ := witness E h t
  exact VariableOrbitLineInclude.visible E h hw i odd u (twist p q t.F) val virt
    (VariableOrbitLineJet.detect h hw t ev low live)

#print axioms witness
#print axioms visible

end
end Proofs.Beal.VariableOrbitLineTable
