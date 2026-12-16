module

public import Proofs.Beal.VariableOrbitShiftPair
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # Eliminate the shifted linear data on every odd orbit with visible axis shifts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftAxis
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
local notation "E" => CyclotomicField (p*q) ℚ
local notation "d₀" => orderOf (q:ZMod p)
local notation "K" => GaloisField q d₀
local notation "U" => (ZMod p)ˣ
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 4500000
set_option maxRecDepth 9800

theorem exclude (hv : IsPrimitiveRoot v p) (h : VariableAwayFields.Range p q) (odd : Odd q)
    (laws : Laws) (big : 7≤p) (degree : Odd d₀)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L) (table : Table h.ne.symm)
    (vis : ∀ {w : K} (hw : IsPrimitiveRoot w p), Shift h .axis odd hw)
    {a b : ℤ} {k : ℕ} (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ b)
    (data : Data p q k a b v) : False := by
  let _ : Fact (Odd q) := ⟨odd⟩
  obtain ⟨g,gen⟩ := primitive_generator q
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root h
  have ord := (GaloisField.finrank q (VariableOrbitJacobiFamily.positive h).ne').symm
  have deg : Odd (Module.finrank (ZMod q) K) := by rw [←ord];exact degree
  exact VariableOrbitShiftPair.contradiction E h hv odd gen hw laws big ord deg test table
    (fun _ => vis _) cop depth data

#print axioms exclude
#print axioms VariableOrbitShiftPair.contradiction

end
end Proofs.Beal.VariableOrbitShiftAxis
