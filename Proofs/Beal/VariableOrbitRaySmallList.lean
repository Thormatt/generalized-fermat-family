module

public import Proofs.Beal.VariableOrbitRaySmallTests
import Mathlib.Tactic

/-! # Literal minimal-field kernels at the nonfixed tame weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySmallList
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableExclusion (powerClass)
open IsDedekindDomain
open VariableSplitTameCriterion (Admissible)
local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitRayTraceModel (Weighted)
local notation "U" => (ZMod p)ˣ
variable {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
open VariableSplitWitt (Shift)
open VariableSplitAssembly (generator reads)
open VariableOrbitRayAxis (ray)
local notation "wd" => fun d : U => phase w (d:ZMod p)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective (primitive hw (Units.ne_zero d)) (RingHom.injective i)


open VariableOrbitRayTame (gal delta delta_r)
open VariableOrbitRayCurve (sd tame_beta)
open VariableOrbitRayTraceBranch (small)
open VariableAwayFields (degree_coprime r)
open VariableOrbitRayKernel (Line)
open VariableSplitTameArithmetic (Blocked)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "δ₀" => delta h E gen
local notation "k₀" => VariableAwayFields.k E h
local notation "ι₀" => algebraMap (VariableAwayFields.k E h) E
local notation "loc" => fun d : U => f E h ((hi) d)
local notation "base" => fun d : U => baseMap E h ((hi) d)
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000


open VariableOrbitRayTraceLine (extend)
open VariableOrbitAffineEnd (On)
local notation "δ" => VariableOrbitWittAction.power q K g (VariableOrbitRayTame.coprime gen)
local notation "sm" => small E h hw
open VariableOrbitRaySmallTests (Lines Early Blocks equivariance)
open VariableKernel (classes_exponent)

def Invisible (l : ℕ) (c : PowerClasses q E) : Prop :=
  Admissible q β₀ (θ).toRingHom c ∧ c≠1 ∧
    (∀ d, powerMap q (sm d) c=1) ∧ powerMap q σ₀ c=c^(g^l:ℕ)

theorem nonfixed (V : Eˣ) (hV : (V:E)=((2*β₀)⁻¹)^2) {l : ℕ}
    (lo : 1≤l) (upper : l<q-1) (c : PowerClasses q E) :
    Lines E h hv br hw gen V l c ↔ Invisible E h hv br hw gen l c := by
  have fix : powerMap q σ₀ (powerClass q V)=powerClass q V := by
    apply congrArg (powerClass q)
    apply Units.ext
    change σ₀ (V:E) = (V:E)
    rw [hV,map_pow,map_inv₀,map_mul,map_ofNat,show σ₀ β₀=β₀ from tame_beta E h hv br gen]
  exact VariableOrbitRayTraceLine.literal (H:=fun _ : U => PowerClasses q (T q K))
    (powerMap q σ₀) (Admissible q β₀ (θ).toRingHom) (fun d => powerMap q (sm d))
    (fun d => powerMap q (sm d) (powerClass q V)) gen (fun _ y => classes_exponent y)
    (fun _ => powerMap q δ) (fun d x => (equivariance E h hw gen d x).symm)
    (fun d => (equivariance E h hw gen d _).trans (congrArg _ fix)) lo upper c

theorem first : Early E h hv br hw gen ↔ ∀ c, ¬ Invisible E h hv br hw gen 1 c := by
  constructor
  · rintro early c ⟨adm,nz,locs,eig⟩
    rw [pow_one] at eig
    obtain ⟨d,ne⟩ := early c nz adm eig
    exact ne (locs d)
  intro kill c nz adm eig
  by_contra! zero
  exact kill c ⟨adm,nz,zero,by rw [pow_one,eig]⟩

#print axioms nonfixed
#print axioms first

end
end Proofs.Beal.VariableOrbitRaySmallList
