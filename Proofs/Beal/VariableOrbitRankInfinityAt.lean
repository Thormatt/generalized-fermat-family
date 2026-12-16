module

public import Proofs.Beal.VariableOrbitRankInfinityOffset
public import Proofs.Beal.VariableOrbitRankInfinitySubtract
public import Proofs.Beal.VariableOrbitRankInfinityVisible
import Mathlib.Tactic

/-! # An actual projected global point with a prescribed reading at every place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityAt
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableWitt
open VariableAmbient hiding J Z
open VariableAwayAssembly (embed)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankInfinityOrbit (X Y Z V)
open VariableOrbitRankProduct (δ)
open VariableOrbitRankInfinityFour (Point Four)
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
    (o : Bool) (r : Fin 4)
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
local notation "F" => C o v
local notation "Z₀" => VariableOrbitRankProduct.Z
local notation "x" => X o r v
local notation "j" => Y o r v
local notation "k" => Z o r v
local notation "l" => V o r v
local notation "A₁" => scale F * u
local notation "B₁" => ordinate g F (Z₀ D₀ S₀ x j) (Z₀ D₀ S₀ x l)
local notation "π'" => ρ q M
local notation "ι'" => incl q M
local notation "χ" => char E h hw i ne
local notation "br" => branch E h hw i (β:=β)
local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => read E h hw i ne

variable (t : (ZMod p)ˣ) {x' d' : W q K} (A : Disk q (ρ q K) x' d')

local notation "s₀" => VariableCharacter.shift q (π A.E)
local notation "z₀" => (phase w (t:ZMod p))^q
local notation "P" => profile g (π A.γ) (scale (C o z₀))
local notation "ν" => tangent ((a:K)-b) n (C o z₀) (X o r z₀) (Y o r z₀) (Z o r z₀)

theorem local_root (hu : ι A.β=small E h hw t β) (ns : 2*C o z₀-1≠0)
    (model : β=embed E h hv (beta g F))
    (big : 32<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (nz : Z₀ D₀ S₀ x l≠0)
    (pow : u^q=Z₀ D₀ S₀ x j*Z₀ D₀ S₀ x k/(Z₀ D₀ S₀ x l)^2)
    (hc : (A₁)^q=(B₁)^2-(beta g F)^2)
    (hr : (scale F)^q=(ref g F)^2-(beta g F)^2) :
    ∃ (y : Fiber E h hw i (β:=β) t) (v' : M),
      specialize E h hw i t (source E h hv gen ne hj hs model hc hr).val=y^(q^m:ℕ) ∧
      Reads q π' ι' (χ t y) v' ∧
      push q (i s₀) v'=2*i (digit q s₀ (P 0) (∑ h' ∈ range g, P h') (2*ν)) := by
  let hw' := primitive hw t.ne_zero
  obtain ⟨hx,hy,hz,hv'⟩ := VariableOrbitRankInfinityOffset.reduced E h hv hw' o r
  have z := VariableOrbitRankInfinityOrbit.labels o r
    (VariableOrbitRankInfinityDistinct.labels hv big o)
  have z' := VariableOrbitRankInfinityOrbit.labels o r
    (VariableOrbitRankInfinityDistinct.labels (VariableOrbitRankInfinityWitt.primitive h hw') big o)
  have eβ : ext q i (ι A.β)=f E h hw i t β := congrArg (ext q i) hu
  simp_rw [VariableOrbitRankInfinitySpecialize.paired E h hv hw i t hj model hc hr gen ne hs]
  exact VariableOrbitRankInfinitySubtract.pair E h hv hw' i A (by omega) div nd hx hy hz hv'
    z' (VariableOrbitRankInfinityOrbit.ratio o r v)
    (VariableOrbitRankInfinityOrbit.ratio o r (z₀)) ns z nz pow hg pos hm solves rfl
    ((map_ne_zero (f E h hw i t)).mpr ne) eβ
    (VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model hc)
    (VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model hr)
    (VariableOrbitRankInfinitySpecialize.conjugate E h hv hw i t hj model hc)
    (VariableOrbitRankInfinitySpecialize.conjugate E h hv hw i t hj model hr)

#print axioms local_root

end
end Proofs.Beal.VariableOrbitRankInfinityAt
