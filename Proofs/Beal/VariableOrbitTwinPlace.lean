module

public import Proofs.Beal.VariableOrbitTwinSubtract
public import Proofs.Beal.VariableOrbitRankInfinityAt
import Mathlib.Tactic

/-! # One negative global point and all of its local readings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinPlace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableWitt
open VariableAmbient hiding J Z
open VariableAwayAssembly (embed)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitTwinPoles (C j k l V)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitTwinModel (tangent)
open VariableOrbitRankProduct (Y)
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
    (o : Bool)
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (VariableAwayAssembly.f E h hw) (embed E h hv)
set_option maxHeartbeats 5800000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 260000

variable [ho : Fact (Odd q)] [Algebra (ZMod q) K] [IsCMField B]
    {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
    {γ : ℕ} (gen : IsPrimitiveRoot (γ:ZMod q) (q-1))
    {β : E} (ne : β≠0) (hj : VariableAwayFields.j E h β=β) (hs : gal h E gen β=β)
    [IsDedekindDomain (Cover q (β^2))]
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
    {a b n : ℤ} {u : B}
local notation "U" => (ZMod p)ˣ
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "F" => C v
local notation "A₁" => scale F * u
local notation "B₁" => ordinate g F (Y D₀ S₀ (j o v)) (Y D₀ S₀ (l o v))
local notation "π'" => ρ q M
local notation "ι'" => incl q M
local notation "χ" => char E h hw i ne
local notation "br" => branch E h hw i (β:=β)
local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => read E h hw i ne

variable (t : (ZMod p)ˣ) {x' d' : W q K} (A : Disk q (ρ q K) x' d')

local notation "s₀" => VariableCharacter.shift q (π A.E)
local notation "z₀" => (phase w (t:ZMod p))^q
local notation "P" => profile g (π A.γ) (scale (C z₀))
local notation "ν" => tangent ((a:K)-b) n o z₀

theorem local_root (hu : ι A.β=small E h hw t β)
    (model : β=embed E h hv (beta g F))
    (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (nz : Y D₀ S₀ (l o v)≠0)
    (pow : u^q=Y D₀ S₀ (j o v)*Y D₀ S₀ (k o v)/(Y D₀ S₀ (l o v))^2)
    (hc : (A₁)^q=(B₁)^2-(beta g F)^2)
    (hr : (scale F)^q=(ref g F)^2-(beta g F)^2) :
    ∃ (y : Fiber E h hw i (β:=β) t) (v' : M),
      specialize E h hw i t (source E h hv gen ne hj hs model hc hr).val=y^(q^m:ℕ) ∧
      Reads q π' ι' (χ t y) v' ∧
      push q (i s₀) v'=2*i (digit q s₀ (P 0) (∑ h' ∈ range g, P h') (2*ν)) := by
  let hw' := primitive hw t.ne_zero
  have hz := VariableOrbitRankInfinityWitt.root E h hv hw'
  have s := VariableOrbitRankInfinityWitt.primitive h hw'
  have eβ : ext q i (ι A.β)=f E h hw i t β := congrArg (ext q i) hu
  simp_rw [VariableOrbitRankInfinitySpecialize.paired E h hv hw i t hj model hc hr gen ne hs]
  exact VariableOrbitTwinSubtract.pair E h hv hw' o i A big div nd hz s hv
    nz pow hg pos hm solves rfl
    ((map_ne_zero (f E h hw i t)).mpr ne) eβ
    (VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model hc)
    (VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model hr)
    (VariableOrbitRankInfinitySpecialize.conjugate E h hv hw i t hj model hc)
    (VariableOrbitRankInfinitySpecialize.conjugate E h hv hw i t hj model hr)

#print axioms local_root

end
end Proofs.Beal.VariableOrbitTwinPlace
