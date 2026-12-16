module

public import Proofs.Beal.VariableOrbitRayTraceSolves
public import Proofs.Beal.VariableOrbitRayInteger
import Mathlib.Tactic

/-! # Signed primitive exclusion with the full residue trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceInteger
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
open VariableQuotient (NoInvertedClasses)
open VariableOrbitRayTraceSolves (Inputs)

open VariableRealUnit (RealBranches)
def Entry (q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → c≠0 → RealBranches hv q a b

omit [Fact (Odd q)] in
include h odd in
theorem base
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hv q)
    (minus : NoInvertedClasses q B) (classes : NormClasses q B) (detect : UnitDetection q B) :
    Entry hv q := by
  have large : 2 < q := by
    obtain ⟨n,e⟩ := odd
    have := hq.out.two_le
    omega
  exact fun _ _ _ => VariableSplitCriterion.real_branches hv h large slope sieve minus classes detect

theorem excluded (entry : Entry hv q)
    (ord : orderOf (q:ZMod p)=Module.finrank (ZMod q) K)
    (recip : Principal p (Module.finrank (ZMod q) K) E)
    (fail : ∀ t, ¬ VariableOrbitRayObstruction.Relations (p:=p) (VariableOrbitRayTraceScale.profile q t w))
    (visible : ∀ t d, Shift h t odd ((hd) d))
    (inputs : ∀ t, Inputs E h hv t hw gen) : Excluded p q := by
  intro a b c nz prim eq
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := entry prim eq hc
  obtain ⟨t,P,P₀,global⟩ := choose_points hv hab (points hv odd real)
  exact VariableOrbitRayTraceSolves.contradiction E h hv t odd hw gen global ord recip (fail t) (visible t) (inputs t)

#print axioms base
#print axioms excluded

end
end Proofs.Beal.VariableOrbitRayTraceInteger
