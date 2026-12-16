module

public import Proofs.Beal.VariableOrbitRaySolves
public import Proofs.Beal.VariableSplitCriterion
import Mathlib.Tactic

/-! # Primitive integer exclusion under split arithmetic hypotheses -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayInteger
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
variable {w : ZMod q}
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
open VariableOrbitRayFourier (phase primitive)
open VariableOrbitRayPrincipal (Principal)
open VariableOrbitRayCriterion (Weighted)
local notation "U" => (ZMod p)ˣ
variable {M : Type} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
open VariableSplitWitt (Shift)
open VariableSplitAssembly (generator reads)
open VariableOrbitRayAxis (ray)
local notation "wd" => fun d : U => phase w (d:ZMod p)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective (primitive hw (Units.ne_zero d)) (RingHom.injective i)
variable [Fact (Odd q)]

open VariableOrbitRayTame (gal delta delta_r)
open VariableOrbitRayCurve (sd tame_beta)
open VariableOrbitRayCanonical (small)
open VariableAwayFields (degree_coprime r)
open VariableOrbitRayKernel (Line)
open VariableSplitTameArithmetic (Blocked)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

open VariableOrbitRayApplication (Tests)
set_option maxHeartbeats 4600000
set_option maxRecDepth 8800
open VariableMultiples (Excluded)
open VariableRealUnit (UnitDetection)
open VariableQuotient (NoInvertedClasses)
open VariableOrbitRaySolves (Inputs)

theorem excluded
    (slope : VariableAwaySlope.Sound p q) (sieve : VariableDiagonalSieve.Tests hv q)
    (minus : NoInvertedClasses q B) (classes : NormClasses q B) (detect : UnitDetection q B)
    (recip : Principal p E) (visible : ∀ t d, Shift h t odd ((hd) d))
    (inputs : ∀ t, Inputs E h hv t hw gen) : Excluded p q := by
  intro a b c nz prim eq
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp nz
  have real := VariableSplitCriterion.real_branches hv h (h.odd.trans (VariableOrbitRayCanonical.lt hw))
    slope sieve minus classes detect prim eq hc
  obtain ⟨t,P,P₀,global⟩ := choose_points hv hab (points hv odd real)
  exact VariableOrbitRaySolves.contradiction E h hv t odd hw gen global recip (visible t) (inputs t)

#print axioms excluded

end
end Proofs.Beal.VariableOrbitRayInteger
