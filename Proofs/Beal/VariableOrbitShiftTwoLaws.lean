module

public import Proofs.Beal.VariableOrbitShiftPrimaryLaw
public import Proofs.Beal.VariableOrbitShiftArtin
public import Proofs.Beal.VariableOrbitShiftLong
import Mathlib.Tactic

/-! # The scalar-free family criterion with just two global inputs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftTwoLaws
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitShiftChecklist (Range)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitShiftLong (Long Short)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitProgressionFamily (Linear)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "B" => CyclotomicField p ℚ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 5200000
set_option maxRecDepth 9500

theorem linear (laws : Laws) (h : Range p q) (lin : Linear p q) (vis : Visible h.away h.odd) :
    Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,h.away.odd⟩
  have rows := (VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd).mp lin
  intro a b c nz gc
  exact VariableOrbitShiftArtin.linear laws h lin vis
    (VariableOrbitShiftPrimaryLaw.primary laws h.away (by have := h.right; omega) rows.1 rows.2.1) nz gc

theorem integer (laws : Laws) (h : Range p q) (pass : Pass p q) : Excluded p q := by
  obtain ⟨_,lin,vis⟩ := (VariableOrbitShiftGCD.exact_test h).mp pass
  intro a b c nz gc
  exact linear laws h lin vis nz gc

theorem reduced (laws : Laws) (h : Range p q) (size : Long p q) (pass : Short p q) :
    Excluded p q :=
  integer laws h ((VariableOrbitShiftLong.reduced h size).mp pass)

#print axioms linear
#print axioms integer
#print axioms reduced

end
end Proofs.Beal.VariableOrbitShiftTwoLaws
