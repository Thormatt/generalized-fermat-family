module

public import Proofs.Beal.VariableOrbitShiftEntry
public import Proofs.Beal.VariableOrbitShiftChecklist
import Mathlib.Tactic

/-! # Shifted exclusion with direct real powers and two Artin laws

A primary power condition replaces both the circular-unit test and its
index law. The more restricted version separates the direct test and
the exceptional positive diagonals. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftArtin
open NumberField
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftPrimary (Primary Tests)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitCompositeKill (Table)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitRayOrbitSum (primitive)
open VariableMultiples (Excluded)
noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 9500

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "K" => GaloisField q d₀
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B

local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

theorem of_tests (laws : Laws) (h : Range p q) (cp : q.Coprime (p-1))
    (weights : ∃ W, Certificate q (-1:U) W) (table : Table h.ne)
    (vis : Visible h.away h.odd) (checks : Tests hv q) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,h.away.odd⟩
  let _ : Fact (Odd q) := ⟨h.odd⟩
  obtain ⟨W,base⟩ := weights
  obtain ⟨g,gen⟩ := VariableOrbitCompositeFamily.primitive_generator q
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root h.away
  have ord := (GaloisField.finrank q (VariableOrbitJacobiFamily.positive h.away).ne').symm
  obtain ⟨dg,ram⟩ := VariableOrbitProjectRestricted.both hv h.away h.right h.nonsplit
    table laws base cp
  have axis := fun {a b : ℤ} {k : ℕ} (ab : IsCoprime a b) (db : (q:ℤ)^2 ∣ b)
      (data : VariableOrbitProjectAxisLinear.Data p q k a b (IsCyclotomicExtension.zeta p ℚ B)) =>
    VariableOrbitShiftAxis.exclude hv h.away h.odd laws h.left h.degree base table
      (vis .axis) ab db data
  intro a b c nz cop
  exact VariableOrbitShiftInteger.excluded E h.away hv h.odd hw gen base
    (VariableOrbitShiftEntry.enter hv h.away h.odd cp checks h.slope base dg ram axis)
    ord (ord ▸ h.degree) (VariableOrbitRayLinux.trace_pq laws.artin p q _ E)
    (fun t i => vis t (primitive hw (Units.ne_zero i)))
    (VariableOrbitShiftReady.inputs E h.away hv hw gen laws ord base table) axis nz cop

theorem integer (laws : Laws) (h : Range p q) (cp : q.Coprime (p-1))
    (weights : ∃ W, Certificate q (-1:U) W) (table : Table h.ne)
    (vis : Visible h.away h.odd) (primary : Primary q B) : Excluded p q :=
  of_tests laws h cp weights table vis (primary.tests hv)

theorem linear (laws : Laws) (h : Range p q) (lin : Linear p q)
    (vis : Visible h.away h.odd) (primary : Primary q B) : Excluded p q :=
  integer laws h (VariableOrbitShiftChecklist.coprime h lin) lin.weights
    (lin.table h.ne) vis primary

#print axioms of_tests
#print axioms integer
#print axioms linear
end
end Proofs.Beal.VariableOrbitShiftArtin
