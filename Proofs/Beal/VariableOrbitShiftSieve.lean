module

public import Proofs.Beal.VariableOrbitShiftAxis
public import Proofs.Beal.VariableOrbitProjectAxisSieve
public import Proofs.Beal.VariableOrbitProjectRestricted
public import Proofs.Beal.VariableOrbitUniversalCyclotomic
import Mathlib.Tactic

/-! # Discharge the ramified axis sieve and both restricted diagonal sieves simultaneously -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftSieve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitCompositeKill (Table)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitProjectAxisLinear (Data)
open VariableOrbitCompositeFamily (primitive_generator)
open VariableSplitWitt (Shift)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
local notation "d₀" => orderOf (q:ZMod p)
local notation "K" => GaloisField q d₀
local notation "U" => (ZMod p)ˣ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 4500000
set_option maxRecDepth 9800


open VariableOrbitRayUnitTransfer (Test)
open VariableOrbitDiagonalRestricted (Tests)
open VariableOrbitUniversalCyclotomic (Visible)
set_option maxHeartbeats 5500000
theorem both (hv : IsPrimitiveRoot v p) (h : VariableAwayFields.Range p q) (odd : Odd q)
    (laws : Laws) (left : 7≤p) (right : 7≤q) (large : 1<d₀) (degree : Odd d₀)
    (cp : q.Coprime (p-1)) {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    (table : Table h.ne.symm) (vis : Visible h odd)
    (slope : p<q → VariableAwaySlope.Sound p q) (unit : Test q hv) :
    VariableSlopeSieve.RamifiedSieve hv q 1 ∧ Tests hv q := by
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt (by omega) lt
    exact slope gt
  have axis := VariableOrbitProjectAxisSieve.sieve hv h left (by omega) cp unit sound test
    (fun {_ _ _} ab db data => VariableOrbitShiftAxis.exclude hv h odd laws left degree
      test table (vis .axis) ab db data)
  obtain ⟨u,r⟩ := VariableOrbitProjectRestricted.both hv h right large table laws test cp
  exact ⟨axis,cp,fun _ => u,fun _ => axis,fun _ => r⟩

#print axioms both

end
end Proofs.Beal.VariableOrbitShiftSieve
