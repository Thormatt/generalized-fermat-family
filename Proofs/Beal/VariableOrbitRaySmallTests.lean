module

public import Proofs.Beal.VariableOrbitRaySmallWeight
public import Proofs.Beal.VariableOrbitRayTraceSolves
import Mathlib.Tactic

/-! # All tame candidate classes can be selected in the minimal residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySmallTests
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
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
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


def Lines (V : Eˣ) : ℕ → PowerClasses q E → Prop :=
  Line (H:=fun _ : U => PowerClasses q (T q K)) (powerMap q σ₀)
    (Admissible q β₀ (θ).toRingHom) (fun d => powerMap q (sm d)) (fun d => powerMap q (sm d) (powerClass q V)) q g

omit [Algebra (ZMod q) K] in
theorem equivariance (d : U) (c : PowerClasses q E) :
    powerMap q δ (powerMap q (sm d) c) = powerMap q (sm d) (powerMap q σ₀ c) := by
  obtain ⟨z,rfl⟩ := VariableOrbitInflation.onto c
  exact congrArg (powerClass q) (Units.ext
    (VariableOrbitRayAction.compat E h gen ((hd) d) (z:E)).symm)

theorem line (V : Eˣ) (hV : (V:E)=((2*β₀)⁻¹)^2) {l : ℕ} (ne : l≠1)
    (c : PowerClasses q E) :
    Line (H:=fun _ : U => PowerClasses q (T q M)) (powerMap q σ₀)
      (Admissible q β₀ (θ).toRingHom) (fun d => powerMap q (loc d)) (fun d => powerMap q (loc d) (powerClass q V)) q g l c
    ↔ Lines E h hv br hw gen V l c := by
  have fix : powerMap q σ₀ (powerClass q V)=powerClass q V := by
    apply congrArg (powerClass q)
    apply Units.ext
    change σ₀ (V:E) = (V:E)
    rw [hV,map_pow,map_inv₀,map_mul,map_ofNat,show σ₀ β₀=β₀ from tame_beta E h hv br gen]
  have eq (lo : 1≤l) (high : l≤q-1) (eig : powerMap q σ₀ c=c^(g^l:ℕ)) (d : U) :
      On (powerMap q (loc d) (powerClass q V)) (powerMap q (loc d) c) ↔
      On (powerMap q (sm d) (powerClass q V)) (powerMap q (sm d) c) := by
    have pair := fun d => VariableOrbitRayTraceBranch.compatible E h ((hd) d) i
    rw [extend i sm loc pair,extend i sm loc pair]
    apply VariableOrbitRaySmallWeight.reflects i gen lo high ne
    · rw [equivariance E h hw gen,eig,map_pow]
    rw [equivariance E h hw gen,fix]
  constructor
  · rintro ⟨lo,upper,adm,nz,pl,e⟩
    exact ⟨lo,upper,adm,nz,fun d => (eq lo upper e d).mp (pl d),e⟩
  rintro ⟨lo,upper,adm,nz,pl,e⟩
  exact ⟨lo,upper,adm,nz,fun d => (eq lo upper e d).mpr (pl d),e⟩

def Early : Prop := ∀ c : PowerClasses q E, c≠1 → Admissible q β₀ (θ).toRingHom c → powerMap q σ₀ c=c^g →
  ∃ d, powerMap q (sm d) c≠1

def Blocks : Prop :=
  ∀ V : Eˣ, (V:E)=((2*β₀)⁻¹)^2 →
  ∀ l c, l≠1 → Lines E h hv br hw gen V l c →
    Blocked (k:=k₀) (K:=fun _ : U => T q M) q β₀ base c

theorem tests (m : ℕ) (early : 1<m → Early E h hv br hw gen)
    (blocks : Blocks E h hv br hw i gen) :
    VariableOrbitRayTraceApplication.Tests E h hv br hw i gen m := by
  intro V hV
  constructor
  · rintro bound c ⟨_,_,adm,nz,_,eig⟩
    rw [pow_one] at eig
    exact early bound c nz adm eig
  intro l c ne big
  exact blocks V hV l c ne ((line E h hv br hw i gen V hV ne c).mp big)

#print axioms line
#print axioms tests

end
end Proofs.Beal.VariableOrbitRaySmallTests
