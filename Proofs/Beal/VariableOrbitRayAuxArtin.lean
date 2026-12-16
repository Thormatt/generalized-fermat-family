module

public import Proofs.Beal.VariableOrbitRayAuxTrace
import Mathlib.Tactic

/-! # Two Artin laws suffice once the real branches are known -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxArtin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiFamily (Data positive)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)
set_option maxHeartbeats 5600000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "K" => GaloisField q d₀
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ


open VariableOrbitJacobiInterior (Empty)
structure Laws : Prop where
  artin : VariableOrbitRayReciprocity.Principal
  detect : VariableOrbitArtinDetect.Detect
open VariableOrbitCompositeKill (Table)
open VariableOrbitRayTraceInteger (Entry)

theorem middle (laws : Laws) (D : Data p q) (table : Table D.range.ne.symm) (t : VariableCusp.Branch) :
    Empty D t := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  intro l c low high
  exact VariableOrbitCompositeKill.clear E D.range D.hw (GaloisField.finrank q
    (positive D.range).ne').symm hv t D.gen laws.artin laws.detect table low high

/-- Downstream of the real branches the local digit condition and the
scalar exceptions are immaterial. Any proof of Entry works. -/
theorem integer (laws : Laws) (D : Data p q)
    (weights : Certificate q (-1:U) D.L)
    (axis : ∃ y : ZMod p, score q d₀ y≠0)
    (vis : ∀ t {w : K} (hw : IsPrimitiveRoot w p), Shift D.range t D.odd hw)
    (table : Table D.range.ne.symm)
    (entry : let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
             Entry hv q) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  have deg := GaloisField.finrank q (positive D.range).ne'
  have odd : Odd d₀ := by
    obtain ⟨y,ne⟩ := axis
    exact Nat.not_even_iff_odd.mp fun ev => ne (VariableOrbitJacobiAxisFold.even ev y)
  apply VariableOrbitRayTraceChecklist.integer E D.range hv D.odd D.hw D.gen
  refine ⟨entry,deg.symm,VariableOrbitRayLinux.trace_pq laws.artin p q (Module.finrank (ZMod q) K) E,
    (VariableOrbitJacobiAxisTest.criterion D.range.ne.symm D.odd deg.symm weights).mpr ?_,
    VariableOrbitJacobiInfinity.conjugation D.range.odd D.odd (deg.symm ▸ odd) deg.symm weights,
    fun t i => vis t (primitive D.hw (Units.ne_zero i)),?_⟩
  · rw [deg]
    exact axis
  intro t
  exact VariableOrbitRaySmallCriterion.inputs E D.range hv t D.hw D.gen
    (VariableOrbitArtinEarly.early E D.range D.hw deg.symm hv t D.gen
       laws.artin laws.detect weights)
    (VariableOrbitRaySmallSplit.clear E D.range hv t D.hw D.gen weights
       (middle laws D table t))

#print axioms middle
#print axioms integer

end
end Proofs.Beal.VariableOrbitRayAuxArtin
