module

public import Proofs.Beal.VariableOrbitRankInfinityDisk
public import Proofs.Beal.VariableOrbitRankReads
import Mathlib.Tactic

/-! # The branch reading and common first moment on any lift of the twist -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityOrigin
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

omit [Algebra (ZMod q) K] ho in
theorem first (hg : 2*g+1=q) (hu : ι A.β=φ (beta g F))
    (hr : Red π ι (φ (scale F)) (scale F₀)) (nd : scale F₀≠0)
    (center : (scale F)^q=(ref g F)^2-(beta g F)^2) : P 0≠0 := by
  obtain ⟨D,eD,hD⟩ := hr
  refine VariableOrbitRankInfinityExtension.first A hg hD nd ?_
  rw [eD,←map_pow,center,map_sub,map_pow,map_pow,ref,map_div₀,map_pow,map_ofNat,
    ←hu,A.beta_square ι]

omit [Algebra (ZMod q) K] in
theorem reading (hb : β^2=d') (ne : β≠0) (eβ : ext q i (ι A.β)=β) :
    Reads q π' ι' (VariableSplitSigned.signedCharacter q hb ne
      (VariableSplitStable.generator q β hb)) (2*i σ) := by
  rw [integer] at eβ
  have e : ι' (WittVector.map i d)=d' := by rw [←hb,←eβ,←map_pow,←map_pow,←A.square]
  cases e
  cases eβ
  have t : i σ=VariableCharacter.shift q (π' (VariableOrbitRankInfinityBranch.extend i A).E) := by
    simp only [VariableCharacter.shift,map_sub,map_sum,map_inv₀,map_natCast]
    rfl
  rw [t]
  exact VariableOrbitRankReads.generator (VariableOrbitRankInfinityBranch.extend i A)
    (incl_injective q M)

omit [Algebra (ZMod q) K] in
theorem visible (hb : β^2=d') (ne : β≠0) (eβ : ext q i (ι A.β)=β) (nz : σ≠0) :
    VariableSplitSigned.signedCharacter q hb ne (VariableSplitStable.generator q β hb)≠1 := by
  intro e
  have r := reading i A hb ne eβ
  rw [e] at r
  obtain ⟨g,hg⟩ := ho.out
  exact mul_ne_zero (VariableCusp.residue_two_ne hg.symm) ((map_ne_zero i).mpr nz)
    (VariableSplitWitt.detect ho.out _ r)

#print axioms first
#print axioms reading
#print axioms visible

end
end Proofs.Beal.VariableOrbitRankInfinityOrigin
