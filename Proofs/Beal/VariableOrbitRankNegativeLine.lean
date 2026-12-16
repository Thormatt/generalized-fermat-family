module

public import Proofs.Beal.VariableOrbitRankNegativeData
public import Proofs.Beal.VariableOrbitRayAction
import Mathlib.Tactic

/-! # Tame invariance of the local branch line -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankNegativeLine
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
open VariableOrbitRankQuotient (ker signed signed_proj)
open VariableExclusion (powerClass)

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

local notation "φ" => VariableOrbitWittAction.power q M g (VariableOrbitRayTame.coprime gen)

omit ho in
theorem compatibility (t : U) (x : E) : f₀ t (σ₀ x) = φ (f₀ t x) := by
  let hu := VariableOrbitRayOrbitSum.primitive hw t.ne_zero
  change ext q i (VariableAwayAssembly.f E h hu (σ₀ x)) =
    φ (ext q i (VariableAwayAssembly.f E h hu x))
  rw [← VariableOrbitRayTraceBranch.compatible E h hu i,
    ← VariableOrbitRayTraceBranch.compatible E h hu i]
  exact VariableOrbitRayAction.compat E h gen (hu.map_of_injective i.injective) x

omit ho in
theorem equivariance (t : U) (c : PowerClasses q E) :
    powerMap q (f₀ t) (powerMap q σ₀ c) = powerMap q φ (powerMap q (f₀ t) c) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ c
  exact congrArg (powerClass q) (Units.ext (compatibility E h hw i gen t (u:E)))

omit [IsDedekindDomain (Cover q (β^2))] in
include hs in
theorem branch_fixed (t : U) : powerMap q φ (χ₁ t (br t)) = χ₁ t (br t) := by
  have fix := (compatibility E h hw i gen t β).symm.trans (congrArg (f₀ t) hs)
  obtain ⟨a,ha,e⟩ := VariableSplitTorsion.signed_generator (q:=q) rfl ((map_ne_zero (f₀ t)).mpr ne)
  have e' : χ₁ t (br t) = powerClass q a := e
  rw [e']
  apply congrArg (powerClass q)
  apply Units.ext
  change φ (a:T q M) = (a:T q M)
  rw [ha,map_neg,map_inv₀,map_pow,map_mul,map_ofNat,fix]

theorem branch_line (z : core E h hj) (y : L E h hw i (β:=β))
    (e : localize E h hw i hj z = delta E h hw i y) (t : U) :
    ∃ n : ℤ, powerMap q (f₀ t) (chi E h ne hj z) = (χ₁ t (br t))^n := by
  rw [character E h hw i ne hj]
  refine ker (χ₁ t (br t)) (χ₁ t (place E h hw i hj t z)) ?_
  have hpj : proj (br t) (place E h hw i hj t z) = step E h hw i t (y t) := congrFun e t
  rw [← signed_proj (H:=PowerClasses q (T q M)) (χ₁ t) (br t),hpj,step,VariableSplitThirdChain.D_apply,map_div]
  rw [VariableOrbitRankQuotient.invariant (H:=PowerClasses q (T q M)) _ (VariableOrbitRankNegativePlaces.fixed E h hw i t) (χ₁ t)
    (invariant E h hw i ne t),div_self']

include hs in
theorem line (z : core E h hj) (y : L E h hw i (β:=β))
    (e : localize E h hw i hj z = delta E h hw i y) :
    VariableOrbitRankRadical.localMap E h hw i (powerMap q σ₀ (chi E h ne hj z)) =
      VariableOrbitRankRadical.localMap E h hw i (chi E h ne hj z) := by
  funext t
  change powerMap q (f₀ t) (powerMap q σ₀ (chi E h ne hj z)) = powerMap q (f₀ t) (chi E h ne hj z)
  obtain ⟨n,en⟩ := branch_line E h hw i ne hj z y e t
  rw [equivariance E h hw i gen,en,map_zpow,branch_fixed E h hw i gen ne hs]

#print axioms compatibility
#print axioms equivariance
#print axioms branch_fixed
#print axioms branch_line
#print axioms line

end
end Proofs.Beal.VariableOrbitRankNegativeLine
