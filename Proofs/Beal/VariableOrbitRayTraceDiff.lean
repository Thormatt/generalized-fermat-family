module

public import Proofs.Beal.VariableOrbitRayTraceScale
public import Proofs.Beal.VariableOrbitRayWildWitt
public import Proofs.Beal.VariableSplitAssembly
import Mathlib.Tactic

/-! # The signed digit at each embedding after a full residue traversal -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceDiff
open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real)
open VariableAwayJointDisk (curve beta)
open VariableSplitWitt (disk Shift)
open VariableSplitWittDisk
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceScale (weight profile)
open VariableSplitAssembly (generator reads)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)
variable {M : Type*} [Field M] [Finite M] [CharP M q]
local notation "U" => (ZMod p)ˣ
variable [Fact (Odd q)] {a b : ℤ} {P P₀ : Option (F B × F B)}
local notation "Dg" => Reads q (ρ q M) (incl q M)

/-- Express the increment using the signed digit of the rational branch
generator. The exponent is the size of the base residue field. -/
theorem division (d : U) {i : K →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve p q br (i (phase w (d:ZMod p)))))]
    (global : Global hv q a b br P P₀) :
    let hi := (primitive hw d.ne_zero).map_of_injective i.injective
    let X := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ A : ClassGroup (Cover q (localCurve p q br (i (phase w (d:ZMod p))))),
      classMap q (baseMap E h hi) (curve_map E h hv br odd hi) X =
        A ^ (q^(br.depth q a b) : ℕ) ∧
      ∃ s x : M, Dg (χ h br odd hi (generator h br odd hi)) s ∧
        Dg (χ h br odd hi A) x ∧ (Shift h br odd (primitive hw d.ne_zero) → s≠0) ∧
        x^(Nat.card K)-x = -s*i (algebraMap (ZMod q) K
          (weight p q br a b * profile q br w (d:ZMod p))) := by
  intro hi X
  obtain ⟨A,x,val,read,diff⟩ :=
    VariableOrbitRayWildWitt.division E h hv br odd (primitive hw d.ne_zero) solves global
  rw [VariableOrbitRayTraceScale.scaled h br odd hw d a b] at diff
  refine ⟨A,val,_,x,reads h br odd hi,read,fun visible => ?_,diff⟩
  have two : (2:M) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff M q 2).not.mpr
      (hq.out.coprime_iff_not_dvd.mp odd.coprime_two_right)
  exact mul_ne_zero two (Shift.map h br odd (primitive hw d.ne_zero) visible i)

#print axioms division

end
end Proofs.Beal.VariableOrbitRayTraceDiff
