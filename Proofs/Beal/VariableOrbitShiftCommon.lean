module

public import Proofs.Beal.VariableOrbitShiftDiff
public import Proofs.Beal.VariableOrbitRayTraceBranch
import Mathlib.Tactic

/-! # The common multiplier for an entire family of shifted pairs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftCommon
open NumberField VariableWitt VariableAmbient VariableLocalization
open VariableCusp VariableCover VariableCharacter
open VariableAwayJointDisk (curve beta beta_square)
open VariableSplitWitt (Shift)
open VariableSplitWittDisk
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitShiftTangent (traced)
open VariableSplitAssembly (generator)
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)
variable {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "br" => Branch.axis
local notation "wd" => fun d : U => phase w (d:P)
local notation "hd" => fun d : U => primitive hw (Units.ne_zero d)
local notation "hi" => fun d : U => IsPrimitiveRoot.map_of_injective
  (primitive hw (Units.ne_zero d)) (RingHom.injective i)
variable [Fact (Odd q)] [IsDedekindDomain (Cover q (curve E h hv Branch.axis))]
variable {a : ZMod q} {m : ℕ} {j : ZMod p}

local notation "Dg" => Reads q (ρ q M) (incl q M)
variable [∀ d : (ZMod p)ˣ, IsDedekindDomain (Cover q (localCurve p q Branch.axis (i (phase w (d:ZMod p)))))]

theorem roots (X : ClassGroup (Cover q (curve E h hv br)))
    (visible : ∀ d : U, Shift h br odd ((hd) d)) (na : a ≠ 0)
    (localize : ∀ d : U, ∀ [IsDedekindDomain (Cover q (localCurve p q br (i ((wd) d))))],
      VariableOrbitShiftDiff.Pair h odd ((hd) d) i a m j
        (classMap q (baseMap E h ((hi) d)) (curve_map E h hv br odd ((hi) d)) X)) :
    ∃ u : Q, u ≠ 0 ∧
    ∃ A : ∀ d : U, ClassGroup (Cover q (localCurve p q br (i ((wd) d)))), ∀ d : U,
      classMap q (baseMap E h ((hi) d)) (curve_map E h hv br odd ((hi) d)) X =
        A d ^ (q^m : ℕ) ∧
      ∃ s x : M, Dg (χ h br odd ((hi) d) (generator h br odd ((hi) d))) s ∧
        Dg (χ h br odd ((hi) d) (A d)) x ∧ s≠0 ∧
        x^(Nat.card K)-x = -s*i (algebraMap Q K (u * traced q w j (d:P))) := by
  refine ⟨a*2,mul_ne_zero na (VariableOrbitRayAxis.two odd),?_⟩
  choose A val aux using fun d : U =>
    VariableOrbitShiftDiff.division h odd hw i d (localize d) (visible d)
  exact ⟨A,fun d => ⟨val d,aux d⟩⟩

#print axioms roots

end
end Proofs.Beal.VariableOrbitShiftCommon
