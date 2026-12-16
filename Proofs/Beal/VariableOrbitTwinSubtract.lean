module

public import Proofs.Beal.VariableOrbitTwinDisk
import Mathlib.Tactic

/-! # Conjugate subtraction doubles the single-factor tangent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSubtract
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRankInfinityDepth (displacement shift)
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitTwinPoles
open VariableOrbitTwinModel (lead tangent)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {z : B} {z₀ : K} (o : Bool) {a b n : ℤ}
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (f E h hw) (embed E h hv)
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "F" => C z
local notation "F₀" => C z₀
local notation "e₀" => ((q:B)^(m+1))
local notation "Λ" => lead D₀ S₀ (n:B) o z
local notation "ν" => tangent ((a:K)-b) n o z₀
local notation "Y₁" => ordinate g F (VariableOrbitRankProduct.Y D₀ S₀ (j o z)) (VariableOrbitRankProduct.Y D₀ S₀ (l o z))
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500

open VariableSplitLocal (Disk)
open VariableCover
open VariableOrbitRankPoint (profile)
open VariableOrbitRankDigit (push digit)
open VariableOrbitWittInclude (ext integer)
open VariableSplitSamples (Solves)
open VariableCusp (Reads)
open Finset
variable [ho : Fact (Odd q)] [Algebra (ZMod q) K]
  {M : Type*} [Field M] [Finite M] [CharP M q] (i : K →+* M)
  {x' d : W q K} (A : Disk q (ρ q K) x' d)
  {X Y X₀ Y₀ β d' : T q M} [IsDedekindDomain (Cover q d')]
  {u : B}
local notation "π'" => ρ q M
local notation "ι'" => incl q M
local notation "ψ" => RingHom.comp (ext q i) φ
local notation "σ" => VariableCharacter.shift q (π A.E)
local notation "P" => profile g (π A.γ) (scale F₀)

set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000
variable [IsCMField B]
local notation "θ" => IsCMField.complexConj B
local notation "X₁" => scale F*u
local notation "Z₁" => scale F
local notation "Z₂" => ref g F

theorem pair (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hz : Red π ι (φ z) z₀) (s : IsPrimitiveRoot z₀ p) (hz' : IsPrimitiveRoot z p)
    (nz : VariableOrbitRankProduct.Y D₀ S₀ (l o z)≠0)
    (pow : u^q=VariableOrbitRankProduct.Y D₀ S₀ (j o z)*VariableOrbitRankProduct.Y D₀ S₀ (k o z)/(VariableOrbitRankProduct.Y D₀ S₀ (l o z))^2)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (hb : β^2=d') (ne : β≠0) (eβ : ext q i (ι A.β)=β)
    (hc : (ψ X₁)^q=(ψ Y₁)^2-d') (hr : (ψ Z₁)^q=(ψ Z₂)^2-d')
    (hc' : (ψ (θ X₁))^q=(ψ (θ Y₁))^2-d')
    (hr' : (ψ (θ Z₁))^q=(ψ (θ Z₂))^2-d') :
    ∃ (U : ClassGroup (Cover q d')) (y : M),
      (pointIdealClass _ _ hc / pointIdealClass _ _ hr) /
        (pointIdealClass _ _ hc' / pointIdealClass _ _ hr') = U^(q^m:ℕ) ∧
      Reads q π' ι' (VariableSplitSigned.signedCharacter q hb ne U) y ∧
      push q (i σ) y = 2 * i (digit q σ (P 0) (∑ j ∈ range g, P j) (2*ν)) := by
  obtain ⟨U,y,eu,ry,py⟩ := VariableOrbitTwinDisk.single E h hv hw o i A
    big div nd hz s hz' nz pow hg pos hm solves hb ne eβ hc hr rfl rfl rfl rfl
  obtain ⟨nz',pw',ex,ea,er,ey⟩ := VariableOrbitTwinModel.conjugate hz' o g nz pow
  have inv : Red π ι (φ z⁻¹) z₀⁻¹ := by
    rw [map_inv₀]
    exact hz.inv units (s.ne_zero hp.out.ne_zero)
  obtain ⟨U',v',ev,rv,pv⟩ := VariableOrbitTwinDisk.single E h hv hw o i A
    big div nd inv s.inv hz'.inv nz' pw' hg pos hm solves hb ne eβ hc' hr'
    (congrArg ψ ex) (congrArg ψ ea) (congrArg ψ er) (congrArg ψ ey)
  refine ⟨U/U',y-v',by rw [eu,ev,div_pow],by rw [map_div];exact ry.div rv,?_⟩
  rw [VariableOrbitTwinModel.neg s big,VariableOrbitTwinCross.C_inv s big,map_neg,map_neg] at pv
  rw [map_sub,py,pv,two_mul ν,map_add,map_add]
  ring

#print axioms pair

end
end Proofs.Beal.VariableOrbitTwinSubtract
