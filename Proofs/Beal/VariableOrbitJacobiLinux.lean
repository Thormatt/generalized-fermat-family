module

public import Proofs.Beal.VariableOrbitJacobiFolded
public import Proofs.Beal.VariableOrbitRayLinux
public import Proofs.Beal.VariableOrbitRayIndexLinux
import Mathlib.Tactic

/-! # Removing both external laws from the per-prime input -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiLinux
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
variable {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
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
variable [Fact (Odd q)]

open VariableOrbitRayTame (gal delta delta_r)
open VariableOrbitRayCurve (sd tame_beta)
open VariableOrbitRayTraceBranch (small)
open VariableAwayFields (degree_coprime r)
open VariableOrbitRayKernel (Line)
open VariableSplitTameArithmetic (Blocked)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

open VariableOrbitRayTraceApplication (Tests)
set_option maxHeartbeats 4600000
set_option maxRecDepth 8800
open VariableMultiples (Excluded)
open VariableRealUnit (UnitDetection)
open VariableOrbitRayTraceInteger (Entry)
open VariableOrbitRayTraceProfile (Axis Infinity)
open VariableOrbitRayTraceSolves (Inputs)

local notation "degreeK" => Module.finrank (ZMod q) K


open VariableOrbitJacobiLinear (Certificate)

open VariableOrbitJacobiAxisFold (score)
open VariableOrbitRaySmallTests (Early)
open VariableOrbitRaySmallCriterion (Witness inputs)

open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)
open VariableOrbitRayUnitIndex (Index)

open VariableOrbitRayIndexLinux (PrimeIndex)

structure Laws : Prop where
  real : PrimeIndex
  artin : VariableOrbitRayReciprocity.Principal

structure Ready (L : ℕ → ℕ) : Prop where
  weights : Certificate q (-1:U) L
  slope : p < q → VariableAwaySlope.Sound p q
  sieve : VariableDiagonalSieve.Tests hv q
  digits : ∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c
  degree : orderOf (q:ZMod p)=degreeK
  axis : ∃ y : ZMod p, score q degreeK y≠0
  visible : ∀ t d, Shift h t odd ((hd) d)
  early : ∀ t, Early E h hv t hw gen
  blocks : ∀ t, Witness E h hv t hw gen

variable {L : ℕ → ℕ}

variable (laws : Laws) (large : 5≤p)
include laws large

omit [Fact (Odd q)] in
theorem folded (H : Ready E h hv odd hw gen L) :
    VariableOrbitJacobiFolded.Ready E h hv odd hw gen L :=
  ⟨H.weights,H.slope,H.sieve,laws.real p large B,H.digits,H.degree,
    VariableOrbitRayLinux.trace_pq laws.artin p q degreeK E,H.axis,H.visible,H.early,H.blocks⟩

theorem integer (H : Ready E h hv odd hw gen L) : Excluded p q :=
  VariableOrbitJacobiFolded.integer E h hv odd hw gen (folded E h hv odd hw gen laws large H)

#print axioms folded
#print axioms integer

end
end Proofs.Beal.VariableOrbitJacobiLinux
