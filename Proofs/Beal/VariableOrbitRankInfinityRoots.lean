module

public import Proofs.Beal.VariableOrbitRankInfinityAt
import Mathlib.Tactic

/-! # Simultaneous local roots and the digit at the distinguished place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityRoots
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

open VariableOrbitRankReads (Records)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRankInfinityOrbit (value)
open VariableOrbitRankKlein (orbit)
variable (t₀ : (ZMod p)ˣ)
    (X₀ D : (ZMod p)ˣ → W q K)
    (A : ∀ t, Disk q (ρ q K) (X₀ t) (D t))
local notation "s₀" => VariableCharacter.shift q (π (Disk.E (A t₀)))
local notation "P" => profile g (π (Disk.γ (A t₀))) (scale (C o w))
local notation "coef" => 2*((n:K)/((a:K)-b)*(2*C o w-1)/scale (C o w))
local notation "vec" => orbit (VariableOrbitRankOrbit.tangent w) (1:ZMod p)
    (VariableOrbitRankInfinityOrbit.r p o) 4 (VariableOrbitRankInfinityOrbit.s p o)

theorem roots (hu : ∀ t, ι (A t).β=small E h hw t β)
    (off : (phase w (t₀:ZMod p))^q=w) (ns : 2*C o w-1≠0)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (model : β=embed E h hv (beta g F))
    (big : 32<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (four : Four g q D₀ S₀ F v (VariableOrbitRankInfinityDistinct.J o v)
      (v^4) (VariableOrbitRankInfinityDistinct.L o v)) :
    ∃ a' b', (d).loc a'=b'^(q^m:ℕ) ∧ Records q π' ι' (proj (χ t₀ (br t₀))) i
      (i s₀) ((ψ) b' t₀) (digit q s₀ (P 0) (∑ h' ∈ range g, P h') (coef * vec r)) := by
  have pt := VariableOrbitRankInfinityOrbit.point o r four
  obtain ⟨_,_,nz,u',_,pow,hc⟩ := pt
  have hr := four.2.2.2.2.1.symm
  let a' := source E h hv gen ne hj hs model hc.symm hr
  have initial (t : U) : 2*C o ((phase w (t:ZMod p))^q)-1≠0 :=
    VariableOrbitRankInfinityPlaces.everywhere hw degree size ns
      (VariableOrbitRankInfinityWitt.primitive h (primitive hw t.ne_zero))
  have ex := fun t : U => VariableOrbitRankInfinityAt.local_root E h hv hw o r i gen ne hj hs
    t (A t) (hu t) (initial t) model big div nd hg pos hm solves nz pow hc.symm hr
  choose y v' ey read' digit' using ex
  refine ⟨a',fun t => proj (br t) (y t),?_,χ t₀ (y t₀),v' t₀,rfl,read' t₀,?_⟩
  · funext t
    change proj (br t) (specialize E h hw i t a'.val) = (proj (br t) (y t))^(q^m)
    rw [show specialize E h hw i t a'.val = (y t)^(q^m) from ey t,map_pow]
  have e := digit' t₀
  rw [off,VariableOrbitRankInfinityOrbit.value o r hw big] at e
  exact e

#print axioms roots

end
end Proofs.Beal.VariableOrbitRankInfinityRoots
