module

public import Proofs.Beal.VariableOrbitRayCanonical
public import Proofs.Beal.VariableOrbitRayTerminal
public import Proofs.Beal.VariableOrbitRayKilled
import Mathlib.Tactic

/-! # Uniform split roots with their signed Witt digits -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayFamily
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
variable {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
open VariableSplitWitt (Shift)
open VariableSplitAssembly (generator reads)
open VariableOrbitRayAxis (ray)
local notation "wd" => fun d : U => phase w (d:ZMod p)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective (primitive hw (Units.ne_zero d)) (RingHom.injective i)
variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}
variable [IsDedekindDomain (Cover q (curve E h hv br))]
    [∀ d : (ZMod p)ˣ, IsDedekindDomain (Cover q (localCurve p q br (i (phase w (d:ZMod p)))))]
local notation "Dg" => Reads q (ρ q M) (incl q M)

theorem roots (solves : VariableSplitSamples.Solves q i)
    (global : Global hv q a b br P P₀)
    (visible : ∀ d : U, Shift h br odd ((hd) d)) :
    let X := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ u : ZMod q, u≠0 ∧
    ∃ A : ∀ d : U, ClassGroup (Cover q (localCurve p q br (i ((wd) d)))), ∀ d : U,
      classMap q (baseMap E h ((hi) d)) (curve_map E h hv br odd ((hi) d)) X =
        A d ^ (q^(br.depth q a b) : ℕ) ∧
      ∃ s x : M, Dg (χ h br odd ((hi) d) (generator h br odd ((hi) d))) s ∧
        Dg (χ h br odd ((hi) d) (A d)) x ∧ s≠0 ∧ x^q-x= -s*i (u*ray ((wd) d)) := by
  intro X
  have hg : 2*(q/2)+1=q := by obtain ⟨g,hg⟩ := odd;omega
  refine ⟨_,mul_ne_zero (VariableOrbitRayParameter.nonzero global hg h.ne)
    (VariableOrbitRayBranch.scale_ne h br odd),?_⟩
  choose A x val read diff using fun d : U =>
    VariableOrbitRayWitt.division E h hv br odd ((hd) d) solves global
  refine ⟨A,fun d => ⟨val d,_,x d,reads h br odd ((hi) d),read d,?_,diff d⟩⟩
  have two : (2:M) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff M q 2).not.mpr
      (hq.out.coprime_iff_not_dvd.mp odd.coprime_two_right)
  exact mul_ne_zero two (VariableSplitWitt.Shift.map h br odd ((hd) d) (visible d) i)

#print axioms roots

end
end Proofs.Beal.VariableOrbitRayFamily
