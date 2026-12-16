module

public import Proofs.Beal.VariableOrbitTwinRoots
public import Proofs.Beal.VariableOrbitTwinPair
public import Proofs.Beal.VariableOrbitRankInfinityOrigin
import Mathlib.Tactic

/-! # Cancel the common first moment from an infinity reading at every split place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinEndpoint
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
    {w : ZMod q}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
local notation "π" => ρ q (ZMod q)
local notation "ι" => incl q (ZMod q)
local notation "φ" => RingHom.comp (VariableAwayAssembly.f E h hw) (embed E h hv)
set_option maxHeartbeats 5800000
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
variable (X₀ D : (ZMod p)ˣ → W q (ZMod q))
    (A : ∀ t, Disk q (ρ q (ZMod q)) (X₀ t) (D t))

local notation "s₀" => fun t => VariableCharacter.shift q (π (Disk.E (A t)))
local notation "z₀" => fun t : U => (phase w (t:ZMod p))^q
local notation "P" => fun t => profile g (π (Disk.γ (A t))) (scale (C ((z₀) t)))

open VariableOrbitRankInfinityOrigin (first reading)
open VariableOrbitRankInfinityWitt (units root)
open VariableOrbitRankInfinityResidue (scale_red)

omit [IsCMField B] ho [IsDedekindDomain (Cover q (β^2))] in
theorem moment (model : β=embed E h hv (beta g F)) (big : 7 ≤ p) (hg : 2*g+1=q)
    (t : U) (hu : ι (A t).β=small E h hw t β) : (P) t 0≠0 := by
  let u := primitive hw t.ne_zero
  have s := VariableOrbitRankInfinityWitt.primitive h u
  have rd : Red π ι (small E h hw t (embed E h hv (scale F))) (scale (C ((z₀) t))) := by
    change Red π ι (((VariableAwayAssembly.f E h u).comp (embed E h hv)) (scale F)) _
    rw [VariableOrbitRankInfinitySign.map_scale,VariableOrbitTwinCross.map_C]
    exact scale_red units (VariableOrbitTwinLift.cr units big (root E h hv u) s)
      (VariableOrbitTwinCross.ne s big) (VariableOrbitTwinCross.complement s big)
  have sd : scale (C ((z₀) t)) ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ (VariableOrbitTwinCross.unit s big)))
    (mul_ne_zero (VariableOrbitTwinCross.ne s big) (VariableOrbitTwinCross.complement s big))
  have ref0 := VariableOrbitRankInfinityPoint.reference hg two_ne_zero
    (VariableOrbitTwinCross.ne hv big) (VariableOrbitTwinCross.complement hv big)
    (VariableOrbitTwinCross.unit hv big)
  exact first E h hv u (A t) hg (hu.trans (congrArg (small E h hw t) model)) rd sd ref0.2.symm

local notation "rec" => fun o t b' => Records q π' ι' (proj (χ t (br t))) i
  (i ((s₀) t)) ((ψ) b' t) (digit q ((s₀) t) ((P) t 0) (∑ h' ∈ range g, (P) t h')
    (2*tangent ((a:ZMod q)-b) n o ((z₀) t)))

omit [IsCMField B] [IsDedekindDomain (Cover q (β^2))] in
theorem conflict (hu : ∀ t, ι (A t).β=small E h hw t β)
    (ns : ∀ t, (s₀) t≠0) (model : β=embed E h hv (beta g F))
    (big : 7 ≤ p) (hg : 2*g+1=q) (nd : (a:ZMod q)-b≠0) (nn : (n:ZMod q)≠0)
    (o : Bool) {y₁ y₂ : VariableOrbitRankNegativePlaces.L E h hw i (β:=β)}
    (h₁ : ∀ t : U, (rec) o t y₁) (h₂ : ∀ t : U, (rec) (!o) t y₂)
    (r : ℕ) (e : (ψ) y₂=(ψ) y₁^r) : False := by
  have two : (2:ZMod q)≠0 := VariableCusp.residue_two_ne hg
  apply VariableOrbitTwinPair.incompatible hw big two o (r:ZMod q)
  intro t
  have ht := reading i (A t) rfl ((map_ne_zero (f E h hw i t)).mpr ne)
    (congrArg (ext q i) (hu t))
  have eq := VariableOrbitTwinRead.cancel (VariableCusp.residue_two_ne hg) ht
    (VariableOrbitRankQuotient.ker _) (VariableSplitWitt.detect ho.out)
    (ns t) (moment E h hv hw X₀ D A model big hg t (hu t)) (h₁ t) (h₂ t) r (congrFun e t)
  have s := VariableOrbitRankInfinityWitt.primitive h (primitive hw t.ne_zero)
  have sd : scale (C ((z₀) t)) ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero _ (VariableOrbitTwinCross.unit s big)))
    (mul_ne_zero (VariableOrbitTwinCross.ne s big) (VariableOrbitTwinCross.complement s big))
  have nz := div_ne_zero (mul_ne_zero (div_ne_zero nn nd) (VariableOrbitTwinCross.unit s big)) sd
  rw [tangent,tangent,mul_left_comm (r:ZMod q)] at eq
  have ee := mul_left_cancel₀ two eq
  rw [mul_left_comm (r:ZMod q)] at ee
  have out := mul_left_cancel₀ nz ee
  simpa only [ZMod.pow_card] using out

#print axioms moment
#print axioms conflict

end
end Proofs.Beal.VariableOrbitTwinEndpoint
