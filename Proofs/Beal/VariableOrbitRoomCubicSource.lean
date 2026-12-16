module

public import Proofs.Beal.VariableOrbitRoomCubicSign
public import Proofs.Beal.VariableOrbitRankInfinityGlobal
import Mathlib.Tactic

/-! # The signed row in the common negative source subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicSource
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open NumberField VariableCover
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRoomCubicSign (posNeg)
set_option synthInstance.maxHeartbeats 180000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {β : E} {η x₀ y₀ : B} {x y : Fin 4 → B}
    [IsDedekindDomain (Cover q (β^2))] [Fact (Odd q)]
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (ne : β ≠ 0) (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
    (model : β = embed E h hv η) (hc : ∀ e, (x e)^q=(y e)^2-η^2) (hr : x₀^q=y₀^2-η^2)

def source : VariableOrbitRankNegativeGroup.source E h gen hj hs :=
  posNeg fun e => VariableOrbitRankInfinityGlobal.source E h hv gen ne hj hs model (hc e) hr

theorem source_val : (source E h hv gen ne hj hs model hc hr).val =
    posNeg (fun e => (VariableOrbitRankInfinityGlobal.source E h hv gen ne hj hs model (hc e) hr).val) :=
  rfl

/-- Each side of the signed product has two copies of the reference. -/
theorem cancel {G : Type*} [CommGroup G] (a b : Fin 4 → G) (c d : G) :
    posNeg (fun e => (a e / c)/(b e / d)) = posNeg (fun e => a e / b e) := by
  have aux (e : Fin 4) : (a e / c)/(b e / d) = (a e / b e)/(c / d) := div_div_div_comm ..
  simp only [posNeg,aux,div_mul_div_comm,div_div_div_cancel_right]

#print axioms source_val
#print axioms cancel

end
end Proofs.Beal.VariableOrbitRoomCubicSource
