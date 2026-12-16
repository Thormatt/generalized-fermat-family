module

public import Proofs.Beal.VariableOrbitRoomCubicAt
public import Proofs.Beal.VariableOrbitRankInfinityRoots
import Mathlib.Tactic

/-! # Simultaneous local division of one global class at triple depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableWitt
open VariableAmbient hiding J Z
open VariableAwayAssembly (embed)
open VariableOrbitRankInfinityReduction (Red)
open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRoomCubicLabels (cubic L)
open VariableOrbitRoomCubicPacket (Packet)
open VariableOrbitRoomCubicMoments (coef)
open VariableOrbitRankProduct (δ)
open VariableOrbitRankInfinityFour (Point Four)
open VariableOrbitRayOrbitSum (primitive phase)
open VariableOrbitRayTraceBranch (small)
open VariableSplitLocal (Disk)
open VariableOrbitRoomCubicConstants (profile)
open VariableOrbitRankDigit (push digit)
open VariableOrbitWittInclude (ext)
open VariableSplitSamples (Solves)
open VariableCusp (Reads)
open Finset
open VariableOrbitRayTame (gal)
open VariableOrbitRankNegativePlaces (Fiber f branch char)
open VariableOrbitRankNegativeData (data specialize)
open VariableOrbitRankNegativeRead (read)
open VariableOrbitRoomCubicSource (source)
open VariableOrbitRankQuotient (proj ModOut)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    (r : Fin 8)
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
    {a b n : ℤ} {u : Fin 4 → B}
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
open VariableOrbitRankInfinityVisible (Bright)
variable (t₀ : (ZMod p)ˣ)
    (X₀ D : (ZMod p)ˣ → W q K)
    (A : ∀ t, Disk q (ρ q K) (X₀ t) (D t))
local notation "s₀" => VariableCharacter.shift q (π (Disk.E (A t₀)))
local notation "P" => profile q g (π (Disk.γ (A t₀))) (scale (C w))

theorem roots (hu : ∀ t, ι (A t).β=small E h hw t β)
    (off : (phase w (t₀:ZMod p))^q=w)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (model : β=embed E h hv (beta g F))
    (big : 32<p) (large : 7≤q) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (packet : Packet g q a b v r u) :
    ∃ a' b', (d).loc a'=b'^(q^(3*m):ℕ) ∧ Records q π' ι' (proj (χ t₀ (br t₀))) i
      (i s₀) ((ψ) b' t₀) (digit q s₀ (P 0) (∑ h' ∈ range g, P h')
        (coef a b n w * cubic (L (w^2)) r)) := by
  let a' := source E h hv gen ne hj hs model packet.curve packet.reference
  have initial (t : U) : 2*C ((phase w (t:ZMod p))^q)-1≠0 :=
    (VariableOrbitRoomCubicDegree.good (VariableOrbitRankInfinityWitt.primitive h
      (primitive hw t.ne_zero)) big degree size).2.2
  have ex := fun t : U => VariableOrbitRoomCubicAt.local_root E h hv hw r i gen ne hj hs
    t (A t) (hu t) (initial t) model big large div nd hg pos hm solves packet
  choose y v' ey read' digit' using ex
  refine ⟨a',fun t => proj (br t) (y t),?_,χ t₀ (y t₀),v' t₀,rfl,read' t₀,?_⟩
  · funext t
    change proj (br t) (specialize E h hw i t a'.val) = (proj (br t) (y t))^(q^(3*m))
    rw [show specialize E h hw i t a'.val = (y t)^(q^(3*m)) from ey t,map_pow]
  have e := digit' t₀
  rw [off] at e
  exact e

#print axioms roots

end
end Proofs.Beal.VariableOrbitRoomCubicLocal
