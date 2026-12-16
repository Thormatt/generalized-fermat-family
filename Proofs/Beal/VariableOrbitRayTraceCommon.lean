module

public import Proofs.Beal.VariableOrbitRayTraceDiff
public import Proofs.Beal.VariableOrbitRayTraceBranch
import Mathlib.Tactic

/-! # A common prime-field factor for the branch digits in all embeddings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceCommon
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real)
open VariableAwayJointDisk (curve beta)
open VariableSplitWitt (disk Shift)
open VariableSplitWittDisk
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceScale (weight profile)
open VariableSplitAssembly (generator)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000


variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)
variable {M : Type*} [Field M] [Finite M] [CharP M q]
local notation "U" => (ZMod p)ˣ
variable (i : K →+* M)
local notation "wd" => fun d : U => phase w (d:ZMod p)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective
  (primitive hw (Units.ne_zero d)) (RingHom.injective i)
variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}
variable [IsDedekindDomain (Cover q (curve E h hv br))]
    [∀ d : (ZMod p)ˣ, IsDedekindDomain (Cover q (localCurve p q br (i (phase w (d:ZMod p)))))]
local notation "Dg" => Reads q (ρ q M) (incl q M)

set_option maxHeartbeats 2800000 in
/-- At each primitive phase divide the same quotient of point classes.
The first digit of each root has a prescribed Frobenius difference, up to
the local signed generator digit and a single global nonzero scalar. -/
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
        Dg (χ h br odd ((hi) d) (A d)) x ∧ s≠0 ∧
        x^(Nat.card K)-x= -s*i (algebraMap (ZMod q) K (u*profile q br w (d:ZMod p))) := by
  intro X
  refine ⟨weight p q br a b,VariableOrbitRayTraceScale.weight_ne h odd global,?_⟩
  choose A val aux using fun d : U =>
    VariableOrbitRayTraceDiff.division E h hv br odd hw d solves global
  refine ⟨A,fun d => ⟨val d,?_⟩⟩
  obtain ⟨s,x,hs,hx,nonzero,diff⟩ := aux d
  exact ⟨s,x,hs,hx,nonzero (visible d),diff⟩

#print axioms roots

end
end Proofs.Beal.VariableOrbitRayTraceCommon
