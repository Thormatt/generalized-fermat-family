module

public import Proofs.Beal.VariableOrbitShiftLate
import Mathlib.Tactic

/-! # Exclude signed, permuted and divisible exponents after the remaining rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLateLift
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitShiftPairs (pairs k Good)
open VariableOrbitShiftGCD (Pass)
open VariableOrbitShiftLong (Short Long)
open VariableOrbitShiftChecklist (Range)
open VariableOrbitReverseReduction (Late)
open VariableOrbitReverseRange (Initial)
open VariableMultiples (Excluded)
open VariableOrbitRayAuxArtin (Laws)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "d₀" => orderOf (q:ZMod p)

def Divisible (p q : ℕ) : Prop :=
  ∀ {A W C x y z : ℕ}, A≠0 → W≠0 → C≠0 →
    ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨ (p ∣ x ∧ q ∣ y ∧ p ∣ z)) →
    A^x + W^y = C^z → 1 < Finset.gcd {A,W,C} id

theorem lift (laws : Laws) (h : Range p q) (lt : p<q) (ok : Good (k t) p q)
    (late : Late p q (2*k t+1)) : Excluded p q ∧ Divisible p q := by
  have pass := (VariableOrbitShiftLate.remaining h lt ok).2.mpr late
  have excluded : Excluded p q := VariableOrbitShiftTwoLaws.integer laws h pass
  refine ⟨excluded,?_⟩
  intro A W C x y z a b c sig eq
  exact VariableMultiples.multiples excluded (hp.out.odd_of_ne_two h.away.odd.ne') a b c sig eq

#print axioms lift

end
end Proofs.Beal.VariableOrbitShiftLateLift
