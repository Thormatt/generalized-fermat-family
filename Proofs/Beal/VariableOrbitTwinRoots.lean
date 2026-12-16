module

public import Proofs.Beal.VariableOrbitTwinPlace
public import Proofs.Beal.VariableOrbitTwinPower
public import Proofs.Beal.VariableOrbitRankInfinityRoots
import Mathlib.Tactic

/-! # Two simultaneous systems of readings in the same endpoint group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinRoots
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


open VariableOrbitRankReads (Records)
open VariableOrbitRankInfinityPower (Data)
variable (X₀ D : (ZMod p)ˣ → W q K)
    (A : ∀ t, Disk q (ρ q K) (X₀ t) (D t))

local notation "s₀" => fun t => VariableCharacter.shift q (π (Disk.E (A t)))
local notation "z₀" => fun t : U => (phase w (t:ZMod p))^q
local notation "P" => fun t => profile g (π (Disk.γ (A t))) (scale (C ((z₀) t)))

theorem roots (hu : ∀ t, ι (A t).β=small E h hw t β)
    (model : β=embed E h hv (beta g F))
    (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (input : Data p q a b v) :
    ∃ a' b', (d).loc a'=b'^(q^m:ℕ) ∧ ∀ t : U, Records q π' ι' (proj (χ t (br t))) i
      (i ((s₀) t)) ((ψ) b' t) (digit q ((s₀) t) ((P) t 0) (∑ h' ∈ range g, (P) t h')
        (2*tangent ((a:K)-b) n o ((z₀) t))) := by
  obtain ⟨_,_,nz,u',pow⟩ := VariableOrbitTwinPower.paired hv big input o
  have a₀ := VariableOrbitTwinCross.ne hv big
  have b₀ := VariableOrbitTwinCross.complement hv big
  have e₀ := VariableOrbitTwinCross.unit hv big
  have hc := VariableOrbitRankInfinityPoint.point hg two_ne_zero a₀ b₀ e₀
    (VariableOrbitTwinPoles.interpolate hv big o D₀ S₀) nz pow
  have hr := (VariableOrbitRankInfinityPoint.reference hg two_ne_zero a₀ b₀ e₀).2.symm
  let a' := source E h hv gen ne hj hs model hc.symm hr
  have ex := fun t : U => VariableOrbitTwinPlace.local_root E h hv hw o i gen ne hj hs
    t (A t) (hu t) model big div nd hg pos hm solves nz pow hc.symm hr
  choose y v' ey read' digit' using ex
  refine ⟨a',fun t => proj (br t) (y t),?_,fun t => ⟨χ t (y t),v' t,rfl,read' t,digit' t⟩⟩
  funext t
  change proj (br t) (specialize E h hw i t a'.val) = (proj (br t) (y t))^(q^m)
  rw [show specialize E h hw i t a'.val = (y t)^(q^m) from ey t,map_pow]

#print axioms roots

end
end Proofs.Beal.VariableOrbitTwinRoots
