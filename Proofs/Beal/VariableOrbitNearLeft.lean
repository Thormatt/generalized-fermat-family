module

public import Proofs.Beal.VariableOrbitNearLog
public import Proofs.Beal.VariableOrbitMassPairs
public import Proofs.Beal.VariableOrbitShiftBoxes
import Mathlib.Tactic

/-! # Transfer the exponent bound at a reduced scale to left prime sets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearLeft
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical
open VariableOrbitNearRoot (u)
open VariableOrbitMassPairs (Good)
open VariableOrbitBridgePrimes (allBox)

theorem bound (K : ℕ) (kp : 0<K) : ∀ᶠ t : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ allBox (t^64) →
    (#{p ∈ P | ¬Good p (u K t)} : ℝ) * (Real.log ((t^64:ℕ):ℝ))^2 ≤ (2*(K:ℝ))^4 * (2*((t^64:ℕ):ℝ)) := by
  filter_upwards [VariableOrbitNearLog.bound K kp,eventually_ge_atTop 1] with t h pos
  intro P sub
  let S := {p ∈ P | ¬Good p (u K t)}
  let X := 2*t^64
  let T := {n ∈ Icc 1 X | u K t * Monoid.exponent (ZMod n)ˣ < n}
  have tp : 1≤t^64 := Nat.one_le_pow _ _ pos
  have bounds (p : ℕ) (hp : p ∈ S) : t^64<p ∧ p≤X :=
    mem_Ioc.mp (mem_filter.mp (sub (mem_filter.mp hp).1)).1
  have small : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun p => p-1) ?_ ?_
    · intro p hp
      obtain ⟨lo,hi⟩ := bounds p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
        lt_of_not_ge (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := (bounds p hp).1
    have := (bounds q hq).1
    dsimp at eq
    omega
  have lg : 0 ≤ Real.log ((t^64:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast tp)
  have le : Real.log ((t^64:ℕ):ℝ) ≤ 1+Real.log X := by
    have lt : t^64≤X := by unfold X; omega
    linarith [Real.log_le_log (show 0<((t^64:ℕ):ℝ) by exact_mod_cast tp)
      (show ((t^64:ℕ):ℝ) ≤ X by exact_mod_cast lt)]
  calc
    _ ≤ (T.card:ℝ)*(1+Real.log X)^2 := mul_le_mul (by exact_mod_cast small)
      (pow_le_pow_left₀ lg le 2) (sq_nonneg _) (by positivity)
    _ ≤ (2*(K:ℝ))^4 * (X:ℝ) := h
    _ = _ := by unfold X;push_cast;rfl

#print axioms bound

end
end Proofs.Beal.VariableOrbitNearLeft
