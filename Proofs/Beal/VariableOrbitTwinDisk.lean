module

public import Proofs.Beal.VariableOrbitTwinCoordinates
public import Proofs.Beal.VariableOrbitRankInfinityExtension
import Mathlib.Tactic

/-! # One lifted root and its reading over the common reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinDisk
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

theorem single (big : 7 ≤ p) (div : a+b=(q:ℤ)^(m+1)*n) (nd : (a:K)-b≠0)
    (hz : Red π ι (φ z) z₀) (s : IsPrimitiveRoot z₀ p) (hz' : IsPrimitiveRoot z p)
    (nz : VariableOrbitRankProduct.Y D₀ S₀ (l o z)≠0)
    (pow : u^q=VariableOrbitRankProduct.Y D₀ S₀ (j o z)*VariableOrbitRankProduct.Y D₀ S₀ (k o z)/(VariableOrbitRankProduct.Y D₀ S₀ (l o z))^2)
    (hg : 2*g+1=q) (pos : 0<g) (hm : 1 ≤ m) (solves : Solves q i)
    (hb : β^2=d') (ne : β≠0) (eβ : ext q i (ι A.β)=β)
    (curve : X^q=Y^2-d') (center : X₀^q=Y₀^2-d')
    (ax : X=ψ (scale F*u)) (a₀ : X₀=ψ (scale F)) (b₀ : Y₀=ψ (ref g F))
    (by' : Y=ψ Y₁) :
    ∃ (U : ClassGroup (Cover q d')) (y : M),
      pointIdealClass X Y curve / pointIdealClass X₀ Y₀ center = U^(q^m:ℕ) ∧
      Reads q π' ι' (VariableSplitSigned.signedCharacter q hb ne U) y ∧
      push q (i σ) y = 2 * i (digit q σ (P 0) (∑ j ∈ range g, P j) ν) := by
  obtain ⟨D,y,r,c,hd,rd,ey,rr,rc,py,oy⟩ :=
    VariableOrbitTwinCoordinates.lift (g:=g) E h hv hw o big div nd hz s hz' nz pow
  have t := VariableOrbitTwinCross.unit s big
  have sd : scale F₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ t))
    (mul_ne_zero (VariableOrbitTwinCross.ne s big) (VariableOrbitTwinCross.complement s big))
  refine VariableOrbitRankInfinityExtension.move i A hg pos hm solves hb ne
    ((integer q i _).symm.trans eβ) rd sd rc py rr curve center ?_ ?_ ?_ ?_
  · rw [ax,RingHom.comp_apply,←integer,map_mul φ,←hd,←ey,map_mul ι]
  · rw [a₀,RingHom.comp_apply,←integer,hd]
  · rw [a₀,b₀,ref,map_div₀,map_pow,map_ofNat]
  · rw [by',b₀,RingHom.comp_apply,oy,map_mul,map_sub,map_mul,map_one,
      map_ofNat,integer]
    rfl

#print axioms single

end
end Proofs.Beal.VariableOrbitTwinDisk
