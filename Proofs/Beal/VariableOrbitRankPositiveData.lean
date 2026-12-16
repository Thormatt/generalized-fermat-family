module

public import Proofs.Beal.VariableOrbitRankNegativeData
public import Proofs.Beal.VariableOrbitRankPositiveDivision
import Mathlib.Tactic

/-! # Data on the fixed subgroup over the full family of projected places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPositiveData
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
open VariableOrbitRankPositiveGroup
open VariableOrbitRankNegativePlaces
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankRationalRestrict (Reduced)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankGlobal (Division)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {K M : Type} [Field K] [Finite K] [CharP K q] {w : K}
    [Field M] [Finite M] [CharP M q]
    (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (i : K →+* M)
local notation "U" => (ZMod p)ˣ
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = -β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
local notation "f₀" => f E h hw i
local notation "br" => branch E h hw i (β:=β)
local notation "χ₁" => char E h hw i ne

abbrev specialize (t : U) : A →* Fiber E h hw i (β:=β) t :=
  VariableOrbitRankNegativeData.specialize E h hw i t

def place (t : U) : core E h hj →* Fiber E h hw i (β:=β) t :=
  (specialize E h hw i t).comp (core E h hj).subtype

def localize : core E h hj →* L E h hw i (β:=β) :=
  VariableOrbitRankProjection.localize (J:=Fiber E h hw i (β:=β))
    (place E h hw i hj) (br)

def data : Data (source E h gen hj hs) (core E h hj) (L E h hw i (β:=β))
    (Reduced q (source E h gen hj hs)) (PowerClasses q E) (U → PowerClasses q (T q M)) where
  inc := inc E h gen hj hs
  red := VariableOrbitRankRationalRestrict.red q _
  ρ := rotation E h hj
  σ := sigma E h gen hj hs
  χ := chi E h ne hj
  ι := localize E h hw i hj
  δ := delta E h hw i
  T := powerMap q σ₀
  R := VariableOrbitRankRadical.localMap E h hw i

omit ho in
theorem localize_apply (z : core E h hj) (t : U) :
    localize E h hw i hj z t = proj (br t) (specialize E h hw i t z.val) := rfl

theorem loc_apply (x : source E h gen hj hs) (t : U) :
    (data E h hw i gen ne hj hs).loc x t =
      proj (br t) (specialize E h hw i t x.val) := rfl

theorem character (z : core E h hj) (t : U) :
    powerMap q (f₀ t) (chi E h ne hj z) = χ₁ t (place E h hw i hj t z) :=
  VariableOrbitProjectTwistGlobal.character ne (f₀ t) z.val

omit ho in
theorem commute (z : core E h hj) :
    localize E h hw i hj (D (rotation E h hj) z) = delta E h hw i (localize E h hw i hj z) := by
  funext t
  change proj (br t) (specialize E h hw i t (D ρ₀ z.val)) =
    step E h hw i t (proj (br t) (specialize E h hw i t z.val))
  have e : Function.Semiconj (specialize E h hw i (β:=β) t) ρ₀ (turn E h hw i t) :=
    rotate_commutes q (f₀ t) (map_pow (f₀ t) β 2) _ (xi_primitive E h).pow_eq_one _
      (primitive E h hw i t).pow_eq_one rfl
  rw [step,VariableOrbitRankQuotient.difference_proj,
    VariableSplitThirdChain.D_apply,VariableSplitThirdChain.D_apply,map_div,e z.val]

theorem division : Division (data E h hw i gen ne hj hs) q where
  inc_inj := fun _ _ e => Subtype.ext (congrArg (fun a : core E h hj => a.val) e)
  full := full E h gen hj hs
  kill := VariableOrbitRankRationalRestrict.kill q
  norm := VariableOrbitRankPositiveDivision.orbit E h hj
  divide := VariableOrbitRankPositiveDivision.divide E h ne hj

#print axioms data
#print axioms loc_apply
#print axioms character
#print axioms commute
#print axioms division

end
end Proofs.Beal.VariableOrbitRankPositiveData
