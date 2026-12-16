module

public import Proofs.Beal.VariableOrbitRankInfinityConjugate
public import Proofs.Beal.VariableOrbitRankInfinityOrigin
import Mathlib.Tactic

/-! # Subtracting the two conjugate readings over a common reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinitySubtract
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt
open VariableAmbient hiding J
open VariableAwayAssembly (f embed f_embed)
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityDistinct (Labels J L C)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)

open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankProduct (δ Y)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityFour (Point)
variable {p q m g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {x j k l F : B} {x₀ j₀ k₀ l₀ F₀ : K} {a b n : ℤ}
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "φ" => RingHom.comp (f E h hw) (embed E h hv)
local notation "D₀" => ((a:B)-b)
local notation "S₀" => ((a:B)+b)
local notation "Z₀" => VariableOrbitRankProduct.Z
set_option maxHeartbeats 3300000
set_option maxRecDepth 8500
open VariableOrbitRankInfinityWitt (units)
open VariableOrbitRankInfinitySign (map_scale map_delta map_R)
open VariableOrbitRankInfinityLinear (step)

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
local notation "Y₁" => ordinate g F (Z₀ D₀ S₀ x j) (Z₀ D₀ S₀ x l)
local notation "ν" => tangent ((a:K)-b) n F₀ x₀ j₀ k₀
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

variable [IsCMField B]
local notation "θ" => IsCMField.complexConj B
local notation "X₁" => scale F*u
local notation "Z₁" => scale F
local notation "Z₂" => ref g F

theorem pair (big : 2<p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
  (hx : Red π ι (φ x) x₀) (hj : Red π ι (φ j) j₀)
  (hk : Red π ι (φ k) k₀) (hl : Red π ι (φ l) l₀)
  (s : Labels p x₀ j₀ k₀ l₀) (cc : F=cross (δ x) (δ j) (δ k) (δ l))
  (c₀ : F₀=cross (δ x₀) (δ j₀) (δ k₀) (δ l₀)) (t : 2*F₀-1≠0)
    (z : Labels p x j k l) (nz : Z₀ D₀ S₀ x l≠0)
    (pow : u^q=Z₀ D₀ S₀ x j*Z₀ D₀ S₀ x k/(Z₀ D₀ S₀ x l)^2)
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
  obtain ⟨U,y,eu,ry,py⟩ := VariableOrbitRankInfinityDisk.single E h hv hw i A
    big div nd hx hj hk hl s cc c₀ t z nz pow hg pos hm solves hb ne eβ hc hr rfl rfl rfl rfl
  obtain ⟨nz',pw',ex,e₀,er,ey⟩ := VariableOrbitRankInfinityConjugate.values z cc nz pow g
  have inv {v : B} {r : K} (a : Red π ι (φ v) r) (b : IsPrimitiveRoot r p) :
      Red π ι (φ v⁻¹) r⁻¹ := by
    rw [map_inv₀]
    exact a.inv units (b.ne_zero hp.out.ne_zero)
  have e : F=cross (δ x⁻¹) (δ j⁻¹) (δ k⁻¹) (δ l⁻¹) := by
    simpa only [VariableOrbitRankInfinitySign.delta_inv] using cc
  have e' : F₀=cross (δ x₀⁻¹) (δ j₀⁻¹) (δ k₀⁻¹) (δ l₀⁻¹) := by
    simpa only [VariableOrbitRankInfinitySign.delta_inv] using c₀
  obtain ⟨V,v,ev,rv,pv⟩ := VariableOrbitRankInfinityDisk.single E h hv hw i A big div nd
    (inv hx s.xx) (inv hj s.jj) (inv hk s.kk) (inv hl s.ll)
    (VariableOrbitRankInfinityTangent.mirrored s) e e' t
    (VariableOrbitRankInfinityTangent.mirrored z) nz' pw' hg pos hm solves hb ne eβ hc' hr'
    (congrArg ψ ex) (congrArg ψ e₀) (congrArg ψ er) (congrArg ψ ey)
  refine ⟨U/V,y-v,by rw [eu,ev,div_pow],by rw [map_div];exact ry.div rv,?_⟩
  rw [VariableOrbitRankInfinityTangent.neg (s.xx.ne_zero hp.out.ne_zero)
    (s.jj.ne_zero hp.out.ne_zero) (s.kk.ne_zero hp.out.ne_zero),map_neg,map_neg] at pv
  rw [map_sub,py,pv,two_mul ν,map_add,map_add]
  ring

#print axioms pair

end
end Proofs.Beal.VariableOrbitRankInfinitySubtract
