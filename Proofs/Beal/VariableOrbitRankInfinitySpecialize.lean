module

public import Proofs.Beal.VariableOrbitRankInfinityGlobal
public import Proofs.Beal.VariableOrbitRankNegativeData
import Mathlib.Tactic

/-! # One place reads both pieces of the signed infinity pair -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinitySpecialize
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

open VariableOrbitRankNegativePlaces (Fiber f)
open VariableOrbitRankNegativeData (specialize)
open VariableAmbient VariableWitt

variable {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q] (hw : IsPrimitiveRoot w p) (i : K →+* M)
    (t : (ZMod p)ˣ)

def φ : B →+* T q M := (f E h hw i t).comp ι

local notation "φ₀" => φ E h hv hw i t
local notation "f₀" => f E h hw i t

variable {β : E} {η x y x₀ y₀ : B} (hj : VariableAwayFields.j E h β = β)
    (model : β = embed E h hv η) (hc : x^q=y^2-η^2) (hr : x₀^q=y₀^2-η^2)

include model hc in
theorem curve : (φ₀ x)^q=(φ₀ y)^2-(f₀ β)^2 := by
  rw [← map_pow,hc,map_sub,map_pow,map_pow,model]
  rfl

variable [IsDedekindDomain (Cover q (β^2))]
    [∀ u : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i u β)^2))]

local notation "P" => VariableOrbitRankInfinityGlobal.piece E h hv model hc hr

theorem piece :
    specialize E h hw i t P = pointIdealClass _ _ (curve E h hv hw i t model hc) /
      pointIdealClass _ _ (curve E h hv hw i t model hr) := by
  rw [VariableOrbitRankNegativeData.specialize,VariableOrbitRankInfinityGlobal.piece,map_div]
  exact congrArg₂ (· / ·)
    (point_class_map q f₀ (map_pow f₀ β 2) _ _ (VariableOrbitRankInfinityGlobal.curve E h hv model hc)
      _ _ (curve E h hv hw i t model hc) rfl rfl)
    (point_class_map q f₀ (map_pow f₀ β 2) _ _ (VariableOrbitRankInfinityGlobal.curve E h hv model hr)
      _ _ (curve E h hv hw i t model hr) rfl rfl)

variable [IsCMField B]
local notation "c" => IsCMField.complexConj B

omit [IsDedekindDomain (Cover q (β^2))]
    [∀ u : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i u β)^2))] in
include hj model hc in
theorem conjugate : (φ₀ (c x))^q=(φ₀ (c y))^2-(f₀ β)^2 := by
  have e : ((f₀).comp θ) β = f₀ β := congrArg f₀ hj
  change (f₀ (ι (c x)))^q=(f₀ (ι (c y)))^2-(f₀ β)^2
  rw [← VariableAwayFields.restrict E h ι,← VariableAwayFields.restrict E h ι]
  change ((f₀).comp θ (ι x))^q=((f₀).comp θ (ι y))^2-(f₀ β)^2
  rw [←map_pow,VariableOrbitRankInfinityGlobal.curve E h hv model hc,map_sub,map_pow,map_pow,e]

theorem mirror :
    specialize E h hw i t (theta E h hj P) =
      pointIdealClass _ _ (conjugate E h hv hw i t hj model hc) /
      pointIdealClass _ _ (conjugate E h hv hw i t hj model hr) := by
  have map (a : B) : ((f₀).comp θ) (ι a) = φ₀ (c a) :=
    congrArg f₀ (VariableAwayFields.restrict E h ι a)
  have sd : ((f₀).comp θ) (β^2) = (f₀ β)^2 := by
    rw [map_pow,show ((f₀).comp θ) β=f₀ β from congrArg f₀ hj]
  rw [VariableOrbitRankNegativeData.specialize,theta,VariableSplitCoverAction.class_comp,VariableOrbitRankInfinityGlobal.piece,map_div]
  exact congrArg₂ (· / ·)
    (point_class_map q ((f₀).comp θ) sd _ _ (VariableOrbitRankInfinityGlobal.curve E h hv model hc)
      _ _ (conjugate E h hv hw i t hj model hc) (map x) (map y))
    (point_class_map q ((f₀).comp θ) sd _ _ (VariableOrbitRankInfinityGlobal.curve E h hv model hr)
      _ _ (conjugate E h hv hw i t hj model hr) (map x₀) (map y₀))

variable [Fact (Odd q)] {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (ne : β ≠ 0) (hs : gal h E gen β = β)

theorem paired :
    specialize E h hw i t (VariableOrbitRankInfinityGlobal.source E h hv gen ne hj hs model hc hr).val =
      (pointIdealClass _ _ (curve E h hv hw i t model hc) /
        pointIdealClass _ _ (curve E h hv hw i t model hr)) /
      (pointIdealClass _ _ (conjugate E h hv hw i t hj model hc) /
        pointIdealClass _ _ (conjugate E h hv hw i t hj model hr)) := by
  rw [VariableOrbitRankInfinityGlobal.source_val,map_div,mirror,piece]

#print axioms curve
#print axioms conjugate
#print axioms piece
#print axioms mirror
#print axioms paired

end
end Proofs.Beal.VariableOrbitRankInfinitySpecialize
