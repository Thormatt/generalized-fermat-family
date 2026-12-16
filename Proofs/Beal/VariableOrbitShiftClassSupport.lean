module

public import Proofs.Beal.VariableOrbitBridgeClasses
import Mathlib.Tactic

/-! # Enough transitive residue classes for sparse right sets -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftClassSupport
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter
open VariableOrbitReverseClass (classes)
open VariableOrbitReverseDivisors (totient)

theorem bound : ∀ᶠ t : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime],
    t^64 < p → p ≤ 2*t^64 → p%4=3 → 2*p ≤ t*(classes p).card := by
  obtain ⟨C,hC⟩ := VariableOrbitBridgeClasses.growth 65
  obtain ⟨N,hN⟩ := eventually_atTop.mp VariableOrbitReverseScale.eventual
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (16^65*C*2),
    eventually_ge_atTop N] with t big h ht
  intro p hp lo hi mod
  have high := (Nat.le_self_pow (by decide : 64≠0) t).trans lo.le
  obtain ⟨large,bd⟩ := hN p (ht.trans high)
  have pos : 0<p-1 := by omega
  have m : 16*2^(p-1).primeFactors.card ≤ t := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 65≠0)).mp
    calc
      _ = 16^65*(2^(p-1).primeFactors.card)^65 := mul_pow _ _ _
      _ ≤ 16^65*(C*(p-1)) := Nat.mul_le_mul_left _ (hC _ pos)
      _ ≤ 16^65*(C*(2*t^64)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (16^65*C*2)*t^64 := by simp only [Nat.mul_assoc]
      _ ≤ t*t^64 := Nat.mul_le_mul_right _ h
      _ = t^65 := (pow_succ' _ _).symm
  have w := VariableOrbitReverseClass.count large mod bd
  have u := totient pos
  have v := Nat.mul_lt_mul_of_pos_right w (show 0<2^(p-1).primeFactors.card by positivity)
  have z : p ≤ 8*(classes p).card*2^(p-1).primeFactors.card := by omega
  calc
    _ ≤ 2*(8*(classes p).card*2^(p-1).primeFactors.card) := Nat.mul_le_mul_left _ z
    _ = 16*2^(p-1).primeFactors.card*(classes p).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ m

#print axioms bound

end
end Proofs.Beal.VariableOrbitShiftClassSupport
