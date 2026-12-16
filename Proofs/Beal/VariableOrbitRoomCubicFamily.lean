module

public import Proofs.Beal.VariableOrbitRoomCubicLocal
public import Proofs.Beal.VariableOrbitRoomCubicModel
public import Proofs.Beal.VariableOrbitRoomCubicFirst
public import Proofs.Beal.VariableOrbitRoomCubicNegative
public import Proofs.Beal.VariableOrbitRankInfinityRecord
import Mathlib.Tactic

/-! # The eight simultaneous signed readings with a common nonzero profile -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicFamily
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
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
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

open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityOrigin (reading)
open VariableOrbitRankMany (Family)

theorem family (hu : ∀ t, ι (A t).β=small E h hw t β)
    (off : (phase w (t₀:ZMod p))^q=w)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (model : β=embed E h hv (beta g F))
    (big : 32<p) (large : 7≤q) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (input : Data p q a b v) (useful : s₀≠0) :
    Family (q:=q) (d).loc ψ (3*m) (fun r : Fin 8 => coef a b n w * cubic (L (w^2)) r) := by
  have two : (2:M)≠0 := VariableCusp.residue_two_ne hg
  have hu' : ext q i (ι (A t₀).β)=f E h hw i t₀ β := congrArg (ext q i) (hu t₀)
  have bf : P 0≠0 := VariableOrbitRoomCubicFirst.first hw big large degree size hg (A t₀).nonzero
  have ns := (VariableOrbitRoomCubicDegree.good hw big degree size).2.2
  have nt := VariableOrbitRoomCubicModel.good E h hv hw big ns
  refine ⟨W q M,T q M,M,ModOut (χ t₀ (br t₀)),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,π',ι',proj (χ t₀ (br t₀)),i,i s₀,χ t₀ (br t₀),s₀,
    P 0,∑ n' ∈ range g,P n',Pi.evalMonoidHom (fun t => ModOut (χ t (br t))) t₀,
    two,reading i (A t₀) rfl ((map_ne_zero (f E h hw i t₀)).mpr ne) hu',
    VariableOrbitRankQuotient.ker (χ t₀ (br t₀)),VariableSplitWitt.detect ho.out,useful,bf,?_⟩
  intro r
  obtain ⟨u',pkt⟩ := VariableOrbitRoomCubicPacket.packet hv input hg big nt r
  exact VariableOrbitRoomCubicLocal.roots E h hv hw r i gen ne hj hs
    t₀ X₀ D A hu off degree size model big large div nd hg pos hm solves pkt

omit [Finite K] [Algebra (ZMod q) K] ho in
theorem nonzero (large : 7≤q) (ns : 2*C w-1≠0)
    (nd : (a:K)-b≠0) (nn : (n:K)≠0) : coef a b n w≠0 := by
  have two : (2:K) ≠ 0 := by
    exact_mod_cast VariableOrbitRoomCubicPair.small (K:=K) q large 2 (by decide) (by decide)
  have six : (6:K) ≠ 0 := by
    exact_mod_cast VariableOrbitRoomCubicPair.small (K:=K) q large 6 (by decide) (by decide)
  have c : 1-2*C w ≠ 0 := by rw [←neg_sub];exact neg_ne_zero.mpr ns
  exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero c (div_ne_zero nn nd)))
    (div_ne_zero six (by rw [show (64:K)=2^6 by norm_num];exact pow_ne_zero _ two))

#print axioms family
#print axioms nonzero

end
end Proofs.Beal.VariableOrbitRoomCubicFamily
