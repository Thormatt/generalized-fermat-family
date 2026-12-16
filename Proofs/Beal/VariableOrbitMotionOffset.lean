module

public import Proofs.Beal.VariableOrbitMotionDigit
public import Proofs.Beal.VariableSplitAssembly
import Mathlib.Tactic

/-! # The endpoint resultant forces Frobenius motion at a split place -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMotionOffset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real)
open VariableAwayJointDisk (curve beta beta_square beta_neg)
open VariableSplitWitt (disk TestAt Shift)
open VariableSplitWittDisk
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {w : ZMod q}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


variable [Fact (Odd q)]
variable {a b : ℤ} {P P₀ : Option (F B × F B)}
open VariableSplitAssembly (generator reads)

theorem division {M : Type*} [Field M] [Finite M] [CharP M q]
    {i : ZMod q →+* M} (solves : VariableSplitSamples.Solves q i)
    [IsDedekindDomain (Cover q (curve E h hv br))]
    [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (global : Global hv q a b br P P₀) :
    let hi := hw.map_of_injective i.injective
    let D := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    ∃ u : ClassGroup (Cover q (localCurve p q br (i w))),
      classMap q (baseMap E h hi) (curve_map E h hv br odd hi) D = u^(q^(br.depth q a b) : ℕ) ∧
      powerMap q (H q M) (χ h br odd hi u) = χ h br odd hi u ∧
      (TestAt h br odd hw → ∀ n : ℤ, χ h br odd hi u ≠
        (χ h br odd hi (generator h br odd hi))^n) ∧
      (TestAt h br odd hw → Shift h br odd hw →
       powerMap q (VariableOrbitWittInclude.ext q (frobenius M q))
         (χ h br odd hi u) ≠ χ h br odd hi u) := by
  intro hi D
  obtain ⟨u,t,eq,hd,out⟩ := VariableSplitWittDisk.division E h hv br odd hw solves global
  refine ⟨u,eq,VariableSplitWitt.fixed hd,fun test =>
    VariableSplitLocal.ne_power hd (reads h br odd hi) (out test) (VariableSplitWitt.detect odd),?_⟩
  intro test shiftNZ
  apply VariableOrbitMotionDigit.moving odd hd _ _ (out test)
  · have two : (2:M) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff M q 2).not.mpr
        (hq.out.coprime_iff_not_dvd.mp odd.coprime_two_right)
    exact mul_ne_zero two (VariableSplitWitt.Shift.map h br odd hw shiftNZ i)
  · have prime (x : ZMod q) : (i x)^q=i x := by rw [←map_pow,ZMod.pow_card]
    rw [←VariableSplitWitt.map_residue h br odd hw i]
    simpa only [shift,map_mul,map_ofNat,map_sub,map_sum,map_inv₀,map_natCast]
      using prime (2*shift q (ρ q (ZMod q) (disk h br odd hw).E))

#print axioms division

end
end Proofs.Beal.VariableOrbitMotionOffset
