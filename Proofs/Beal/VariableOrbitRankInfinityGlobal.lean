module

public import Proofs.Beal.VariableOrbitRankNegativeGroup
public import Proofs.Beal.VariableOrbitRayCurve
import Mathlib.Tactic

/-! # The infinity pair as a tame, negative class on the cover -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityGlobal
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayAssembly (embed)
open VariableOrbitRayTame (gal)
open VariableOrbitRayCurve (tame_embed)
open VariableOrbitRankNegativeGroup (theta tame)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
local notation "ι" => embed E h hv
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
variable {β : E} {η x y x₀ y₀ : B} (model : β = embed E h hv η)
    (hc : x^q=y^2-η^2) (hr : x₀^q=y₀^2-η^2)

include model hc in
theorem curve : (ι x)^q = (ι y)^2-β^2 := by
  rw [←map_pow,hc,map_sub,map_pow,map_pow,model]

variable [IsDedekindDomain (Cover q (β^2))]
local notation "A" => ClassGroup (Cover q (β^2))

def piece : A :=
  pointIdealClass _ _ (curve E h hv model hc) / pointIdealClass _ _ (curve E h hv model hr)

variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (ne : β ≠ 0) (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
local notation "σ" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))

theorem fixed : tame E h gen hs (piece E h hv model hc hr) = piece E h hv model hc hr := by
  let sd := VariableOrbitRankNegativeGroup.square σ hs
  change classMap q σ sd _ = _
  rw [piece,map_div]
  exact congrArg₂ (· / ·)
    (point_class_map q σ sd _ _ (curve E h hv model hc) _ _ (curve E h hv model hc)
      (tame_embed E h hv gen _) (tame_embed E h hv gen _))
    (point_class_map q σ sd _ _ (curve E h hv model hr) _ _ (curve E h hv model hr)
      (tame_embed E h hv gen _) (tame_embed E h hv gen _))

variable [ho : Fact (Odd q)]

def source (model : β = embed E h hv η) (hc : x^q=y^2-η^2) (hr : x₀^q=y₀^2-η^2) : VariableOrbitRankNegativeGroup.source E h gen hj hs :=
  ⟨_,VariableOrbitRankNegativeGroup.projected E h gen ne hj hs (fixed E h hv model hc hr gen hs)⟩

theorem source_val : (source E h hv gen ne hj hs model hc hr).val =
    piece E h hv model hc hr / theta E h hj (piece E h hv model hc hr) := rfl

#print axioms curve
#print axioms fixed
#print axioms source_val

end
end Proofs.Beal.VariableOrbitRankInfinityGlobal
