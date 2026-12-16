module

public import Proofs.Beal.VariableOrbitRoomCubicSource
public import Proofs.Beal.VariableOrbitRankInfinitySpecialize
import Mathlib.Tactic

/-! # Specialization of the signed row without the common reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicSpecialize
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableLocalization VariableAmbient VariableWitt
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitRoomCubicSource (source source_val cancel)
open VariableOrbitRoomCubicSign (map_posNeg)
open VariableOrbitRankInfinitySpecialize (curve conjugate)

open NumberField VariableCover
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRoomCubicSign (posNeg)
set_option synthInstance.maxHeartbeats 180000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q] (hw : IsPrimitiveRoot w p) (i : K →+* M)
    (t : (ZMod p)ˣ)
    {β : E} {η x₀ y₀ : B} {x y : Fin 4 → B}
    (hj : VariableAwayFields.j E h β = β)
    (model : β = embed E h hv η) (hc : ∀ e, (x e)^q=(y e)^2-η^2) (hr : x₀^q=y₀^2-η^2)
    [IsDedekindDomain (Cover q (β^2))]
    [∀ u : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i u β)^2))]
    [IsCMField B] [Fact (Odd q)] {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (ne : β ≠ 0) (hs : gal h E gen β = β)

theorem paired :
    VariableOrbitRankNegativeData.specialize E h hw i t (source E h hv gen ne hj hs model hc hr).val =
      posNeg (fun e => pointIdealClass _ _ (curve E h hv hw i t model (hc e)) /
        pointIdealClass _ _ (conjugate E h hv hw i t hj model (hc e))) := by
  rw [source_val,map_posNeg]
  simp only [VariableOrbitRankInfinitySpecialize.paired]
  exact cancel _ _ _ _

#print axioms paired

end
end Proofs.Beal.VariableOrbitRoomCubicSpecialize
