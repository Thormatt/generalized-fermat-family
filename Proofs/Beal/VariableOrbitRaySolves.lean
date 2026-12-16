module

public import Proofs.Beal.VariableOrbitRayApplication
import Mathlib.Tactic

/-! # Eliminate any dependence of the arithmetic tests on the global points -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySolves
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
variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}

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

def Inputs : Prop := ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L q)
    (u : ZMod q →+* L), VariableSplitSamples.Solves q u ∧ Tests E h hv br hw u gen 2

omit [Fact (Odd q)] in
theorem choose (test : ∀ (L : Type) [Field L] [Finite L] [CharP L q] (u : ZMod q →+* L),
    VariableSplitSamples.Solves q u → Tests E h hv br hw u gen 2) :
    Inputs E h hv br hw gen := by
  obtain ⟨L,fl,fin,cp,u,solves⟩ := VariableSplitSamples.finite_extension q (ZMod q)
  exact ⟨L,fl,fin,cp,u,solves,test L u solves⟩

omit [Fact (Odd q)] in
theorem sufficient (tests : Tests E h hv br hw i gen 2) (m : ℕ) :
    Tests E h hv br hw i gen m := by
  intro V hV
  exact ⟨fun _ => (tests V hV).1 (by decide),(tests V hV).2⟩

theorem contradiction (global : Global hv q a b br P P₀) (recip : Principal p E)
    (visible : ∀ d : U, Shift h br odd ((hd) d)) (inputs : Inputs E h hv br hw gen) : False := by
  obtain ⟨L,_,_,_,u,solves,tests⟩ := inputs
  exact VariableOrbitRayApplication.contradiction E h hv br odd hw u gen solves global recip visible
    (sufficient E h hv br hw u gen tests _)

#print axioms choose
#print axioms contradiction

end
end Proofs.Beal.VariableOrbitRaySolves
