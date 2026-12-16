module

public import Proofs.Beal.VariableOrbitTwinEndpoint
public import Proofs.Beal.VariableOrbitTwinAxisRatio
public import Proofs.Beal.VariableOrbitRankInfinityInputs
public import Proofs.Beal.VariableOrbitRankNegativeEndpoint
import Mathlib.Tactic

/-! # An incompatible pair of global readings at infinity without an order restriction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinInfinity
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
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {w : ZMod q}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
local notation "π" => ρ q (ZMod q)
local notation "ι" => incl q (ZMod q)
local notation "φ" => RingHom.comp (VariableAwayAssembly.f E h hw) (embed E h hv)
set_option maxHeartbeats 9100000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 260000

variable [ho : Fact (Odd q)] [IsCMField B]
    {M : Type} [Field M] [Finite M] [CharP M q] (i : (ZMod q) →+* M)
    {γ : ℕ} (gen : IsPrimitiveRoot (γ:ZMod q) (q-1))
    {β : E} (ne : β≠0) (hj : VariableAwayFields.j E h β=β) (hs : gal h E gen β=β)
    [IsDedekindDomain (Cover q (β^2))]
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2))]
    {a b n : ℤ} {u : B}
local notation "U" => (ZMod p)ˣ
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "F" => C v
local notation "π'" => ρ q M
local notation "ι'" => incl q M
local notation "χ" => char E h hw i ne
local notation "br" => branch E h hw i (β:=β)
local notation "d" => data E h hw i gen ne hj hs
local notation "ψ" => read E h hw i ne

open VariableOrbitRankReads (Records)
open VariableOrbitRankInfinityPower (Data)

open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRankInfinityVisible (Bright)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitRankInfinityInputs (visible)
include ho hv gen hj hs

theorem impossible (laws : Laws) {wts : ℕ → ℕ}
    (base : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) wts)
    (rank : count E h ≤ q) (linevis : VariableOrbitLineRank.Visible E h hw i)
    (model : β=embed E h hv (beta g F)) (big : 7 ≤ p) (hg : 2*g+1=q)
    (solves : Solves q i) (bright : ∀ t : U, Bright q (small E h hw t β))
    (virt : Virtuality E h ne)
    (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b) (nz : a+b≠0)
    (input : Data p q a b v) : False := by
  have classes := VariableOrbitClassInput.of_inverse hv h.odd ho.out base
  have good := visible E h hw i ne bright
  have geo := VariableOrbitRankNegativeGeometry.geometry E h hw i gen ne hj hs hv classes virt good
  have le := hq.out.two_le
  obtain ⟨m',n',hm,div,nd,nn⟩ := VariableOrbitRankDepth.extract (ZMod q) (by omega) ab depth nz
  choose x' d' A hu shift using bright
  have points := fun o => VariableOrbitTwinRoots.roots E h hv hw o i gen ne hj hs x' d' A
    hu model big div nd hg (by omega) hm solves input
  obtain ⟨x,y,loc,rec₁⟩ := points false
  obtain ⟨x₂,y₂,loc',rec₂⟩ := points true
  have prop := VariableOrbitTwinRank.order E h hw (VariableOrbitTwinAxisRatio.order hw)
    i gen _ laws rank linevis geo (VariableOrbitRankNegativeRead.read E h hw i ne)
    (VariableOrbitRankNegativePlaces.power E h hw i ne good)
    (VariableOrbitRankRationalRestrict.divide (q:=q))
    (VariableOrbitRankNegativeRead.zero E h hw i gen ne hj hs hv classes virt)
    (VariableOrbitRankNegativeRead.ann E h hw i ne) m' loc loc'
  rcases prop with ⟨r,e⟩ | ⟨r,e⟩
  · exact VariableOrbitTwinEndpoint.conflict E h hv hw i ne x' d' A hu shift model big hg nd nn
      false rec₁ rec₂ r e
  · exact VariableOrbitTwinEndpoint.conflict E h hv hw i ne x' d' A hu shift model big hg nd nn
      true rec₂ rec₁ r e

#print axioms impossible

end
end Proofs.Beal.VariableOrbitTwinInfinity
