module

public import Proofs.Beal.VariableOrbitRankNegativeLine
public import Proofs.Beal.VariableOrbitRankNegativeRead
public import Proofs.Beal.VariableOrbitRankSpecialize
public import Proofs.Beal.VariableOrbitClassInput
import Mathlib.Tactic

/-! # Geometry of the negative subgroup on a real twist -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNegativeGeometry
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableAmbient VariableWitt
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)
open VariableOrbitRankQuotient (ModOut proj)
open VariableOrbitRankNegativeGroup
open VariableOrbitRankNegativePlaces
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankRationalRestrict (Reduced)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)

open VariableOrbitRankNegativeData
open VariableOrbitRankSpecialize (Geometry)
open VariableOrbitJacobiLinear (Certificate)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (i : K →+* M)
local notation "U" => (ZMod p)ˣ
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
local notation "f₀" => f E h hw i
local notation "br" => branch E h hw i (β:=β)
local notation "χ₁" => char E h hw i ne

local notation "d" => data E h hw i gen ne hj hs

variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p)
include hv

theorem geometry (base : VariableQuotient.NoInvertedClasses q B)
    (virt : Virtuality E h ne) (visible : Visible E h hw i ne) :
    Geometry E h hw i gen d where
  t := rfl
  r := rfl
  fixed := fixed_source E h gen hj hs
  zero := VariableOrbitRankNegativeDivision.zero E h gen ne hj hs hv base virt
  rotate := VariableOrbitRankNegativeDivision.invariant E h ne hj
  tame := VariableOrbitRankNegativeDivision.tame_action E h gen ne hj hs
  cross := VariableOrbitRankNegativeDivision.cross E h gen hj hs
  inject := VariableOrbitRankNegativeDivision.injective E h ne hj
  commute := commute E h hw i hj
  local_inj := VariableOrbitRankNegativePlaces.injective E h hw i ne visible
  image := VariableOrbitRankNegativePlaces.image E h hw i
  line := VariableOrbitRankNegativeLine.line E h hw i gen ne hj hs
  signed := VariableOrbitRankNegativeDivision.signed E h ne hj virt
  divide := division E h hw i gen ne hj hs

theorem of_certificate {wgt : ℕ → ℕ} (base : Certificate q (-1:U) wgt)
    (virt : Virtuality E h ne) (visible : Visible E h hw i ne) :
    Geometry E h hw i gen d :=
  geometry E h hw i gen ne hj hs hv (VariableOrbitClassInput.of_inverse hv h.odd ho.out base)
    virt visible

#print axioms geometry
#print axioms of_certificate

end
end Proofs.Beal.VariableOrbitRankNegativeGeometry
