module

public import Proofs.Beal.VariableOrbitRankInfinityRecord
public import Proofs.Beal.VariableOrbitRankDepth
public import Proofs.Beal.VariableOrbitRankInfinityTest
import Mathlib.Tactic

/-! # Four readings on the common infinity twist from a coprime pair -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityInputs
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

open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitRankCharts (Inputs)
open VariableOrbitRankInfinityRecord (scale_ne realized)

omit ho [Algebra (ZMod q) K] [IsCMField B] in
include E h hv hw in
theorem good (big : 32<p) (ns : 2*C o w-1≠0) : 2*F-1≠0 := by
  obtain ⟨t,off⟩ := VariableOrbitRankInfinityOffset.offset h hw
  have rd := VariableOrbitRankInfinityWitt.ratio E h hv (primitive hw t.ne_zero) big o
  rw [off] at rd
  have nz := ((Red.two.mul rd).sub Red.one).nz VariableOrbitRankInfinityWitt.units ns
  intro e
  apply nz
  have u := congrArg ((small E h hw t).comp (embed E h hv)) e
  rw [map_sub,map_mul,map_one,map_ofNat,map_zero] at u
  exact u

omit [Algebra (ZMod q) K] [IsCMField B] [IsDedekindDomain (Cover q (β^2))] in
theorem visible (bright : ∀ t : U, Bright q (small E h hw t β)) :
    VariableOrbitRankNegativePlaces.Visible E h hw i ne := by
  intro t
  obtain ⟨x',d',A,hu,nz⟩ := bright t
  exact VariableOrbitRankInfinityOrigin.visible i A rfl ((map_ne_zero (f E h hw i t)).mpr ne)
    (congrArg (ext q i) hu) nz

theorem inputs (model : β=embed E h hv (beta g F))
    (big : 32<p) (ns : 2*C o w-1≠0)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (hg : 2*g+1=q) (solves : Solves q i)
    (bright : ∀ t : U, Bright q (small E h hw t β))
    (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b) (nonzero : a+b≠0)
    (input : Data p q a b v) : Inputs (p:=p) (q:=q) w (d).loc ψ := by
  have two : (2:K)≠0 := VariableCusp.residue_two_ne hg
  have le := hq.out.two_le
  obtain ⟨m',n',hm,div,nd,nn⟩ := VariableOrbitRankDepth.extract K (by omega) ab depth nonzero
  choose x' d' A hu shift using bright
  obtain ⟨t,off⟩ := VariableOrbitRankInfinityOffset.offset h hw
  have four := VariableOrbitRankInfinityChoice.four hv input hg big (good E h hv hw o big ns)
  have got := realized E h hv hw o i gen ne hj hs t x' d' A hu off ns degree size
    model big div nd hg (by omega) hm solves four (shift t)
  refine ⟨m',2*((n':K)/((a:K)-b)*(2*C o w-1)/scale (C o w)),?_,?_⟩
  · exact mul_ne_zero two (div_ne_zero (mul_ne_zero (div_ne_zero nn nd) ns) (scale_ne o big ns hw))
  cases o
  · exact Or.inr (Or.inl got)
  · exact Or.inr (Or.inr (Or.inl got))

#print axioms good
#print axioms visible
#print axioms inputs

end
end Proofs.Beal.VariableOrbitRankInfinityInputs
