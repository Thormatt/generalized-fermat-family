module

public import Proofs.Beal.VariableOrbitRoomCubicExtension
public import Proofs.Beal.VariableOrbitRoomCubicMoments
public import Proofs.Beal.VariableOrbitRoomCubicSpecialize
public import Proofs.Beal.VariableOrbitRankInfinityAt
import Mathlib.Tactic

/-! # A signed divided row at every place on the cubic chart -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicAt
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


open VariableOrbitWittInclude (integer)
variable (t : (ZMod p)ˣ) {x' d' : W q K} (A : Disk q (ρ q K) x' d')
local notation "s₀" => VariableCharacter.shift q (π A.E)
local notation "z₀" => (phase w (t:ZMod p))^q
local notation "P" => profile q g (π A.γ) (scale (C z₀))

theorem local_root (hu : ι A.β=small E h hw t β) (ns : 2*C z₀-1≠0)
    (model : β=embed E h hv (beta g F))
    (big : 32<p) (large : 7≤q) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (packet : Packet g q a b v r u) :
    ∃ (y : Fiber E h hw i (β:=β) t) (v' : M),
      specialize E h hw i t (source E h hv gen ne hj hs model packet.curve packet.reference).val
        = y^(q^(3*m):ℕ) ∧
      Reads q π' ι' (χ t y) v' ∧
      push q (i s₀) v'=2*i (digit q s₀ (P 0) (∑ h' ∈ range g, P h')
        (coef a b n z₀*cubic (L (z₀^2)) r)) := by
  let hw' := primitive hw t.ne_zero
  have eβ : ext q i (ι A.β)=f E h hw i t β := congrArg (ext q i) hu
  obtain ⟨D,us,hd,rd,near,lin,cub⟩ := VariableOrbitRoomCubicMoments.moments E h hv hw' r
    big large hg hm div nd ns packet
  have ns₀ := VariableOrbitRoomCubicPacket.good (VariableOrbitRankInfinityWitt.primitive h hw') big
  have sd : scale (C z₀) ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ns))
    (mul_ne_zero ns₀.1 ns₀.2)
  have n3 : (3:M) ≠ 0 := by
    exact_mod_cast VariableOrbitRoomCubicPair.small (K:=M) q large 3 (by decide) (by decide)
  simp_rw [VariableOrbitRoomCubicSpecialize.paired E h hv hw i t hj model packet.curve packet.reference gen ne hs]
  refine VariableOrbitRoomCubicExtension.move i A hg pos hm solves rfl
    ((map_ne_zero (f E h hw i t)).mpr ne) ((integer q i _).symm.trans eβ) rd sd n3
    (VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model packet.reference) ?_ ?_
    (fun e => VariableOrbitRankInfinitySpecialize.curve E h hv hw i t model (packet.curve e))
    (fun e => VariableOrbitRankInfinitySpecialize.conjugate E h hv hw i t hj model (packet.curve e))
    (u:=us) ?_ lin cub
  · rw [← integer,hd]
    rfl
  · simp only [ref,map_div₀,map_pow,map_ofNat]
  · intro e
    exact VariableOrbitRoomCubicDisk.move (WittVector.map i) i (ext q i)
      (fun _ => rfl) (fun y => (integer q i y).symm) (near e)

#print axioms local_root

end
end Proofs.Beal.VariableOrbitRoomCubicAt
