module

public import Proofs.Beal.VariableOrbitRaySmallList
public import Proofs.Beal.VariableOrbitRaySmallCriterion
public import Proofs.Beal.VariableOrbitRayTop
import Mathlib.Tactic

/-! # Only interior invisible classes require arithmetic blocks -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySmallSplit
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

open VariableOrbitRaySmallList (Invisible)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRaySmallCriterion (Witness)
variable [ho : Fact (Odd q)] {L : ℕ → ℕ} (test : Certificate q (-1:(ZMod p)ˣ) L)

def Interior : Prop :=
  ∀ l c, 1<l → l<q-1 → Invisible E h hv br hw gen l c →
    Blocked (k:=k₀) (K:=fun _ : U => T q M) q β₀ base c

include test

theorem blocks (inside : Interior E h hv br hw i gen) :
    Blocks E h hv br hw i gen := by
  intro V hV l c ne line
  have lo := line.1
  have upper := line.2.1
  rcases upper.eq_or_lt with rfl|strict
  · exact (VariableOrbitRayTop.of_inverse E h hv br hw gen test V c line).elim
  exact inside l c (by omega) strict
    ((VariableOrbitRaySmallList.nonfixed E h hv br hw gen V hV lo strict c).mp line)

theorem clear (kill : ∀ l c, 1<l → l<q-1 → ¬ Invisible E h hv br hw gen l c) :
    Witness E h hv br hw gen := by
  obtain ⟨N,fN,fin,ch,u,solves⟩ := VariableSplitSamples.finite_extension q K
  exact ⟨N,fN,fin,ch,u,solves,blocks E h hv br hw u gen test
    (fun l c lo lt bad => (kill l c lo lt bad).elim)⟩

#print axioms blocks
#print axioms clear

end
end Proofs.Beal.VariableOrbitRaySmallSplit
