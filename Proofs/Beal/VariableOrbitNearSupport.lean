module

public import Proofs.Beal.VariableOrbitNearRoot
public import Proofs.Beal.VariableOrbitShiftClassSupport
import Mathlib.Tactic

/-! # Large support for full odd order with a variable power saving -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearSupport
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter
open VariableOrbitReverseClass (classes)
open VariableOrbitReverseDivisors (totient)
open VariableOrbitNearRoot (u)

theorem bound (K : ℕ) (pos : 0<K) : ∀ᶠ t : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime],
    t^64 < p → p ≤ 2*t^64 → p%4=3 → 2*p ≤ u K t*(classes p).card := by
  let D := 2*K*64
  obtain ⟨C,hC⟩ := VariableOrbitBridgeClasses.growth (D+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp VariableOrbitReverseScale.eventual
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N,
    (VariableOrbitNearRoot.large K pos).eventually (eventually_ge_atTop (16^(D+1)*C*2)),
    VariableOrbitNearRoot.scale K pos] with t big ht h lim
  intro p hp lo hi mod
  have high := (Nat.le_self_pow (by decide : 64≠0) t).trans lo.le
  obtain ⟨large,bd⟩ := hN p (ht.trans high)
  have nz : 0<p-1 := by omega
  have m : 16*2^(p-1).primeFactors.card ≤ u K t := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (Nat.succ_ne_zero D)).mp
    calc
      _ = 16^(D+1)*(2^(p-1).primeFactors.card)^(D+1) := mul_pow _ _ _
      _ ≤ 16^(D+1)*(C*(p-1)) := Nat.mul_le_mul_left _ (hC _ nz)
      _ ≤ 16^(D+1)*(C*(2*t^64)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (16^(D+1)*C*2)*t^64 := by simp only [Nat.mul_assoc]
      _ ≤ u K t*((u K t)^(2*K))^64 := Nat.mul_le_mul h (Nat.pow_le_pow_left lim.2 _)
      _ = (u K t)^(D+1) := by rw [←pow_mul,pow_succ']
  have w := VariableOrbitReverseClass.count large mod bd
  have phi := totient nz
  have v := Nat.mul_lt_mul_of_pos_right w (show 0<2^(p-1).primeFactors.card by positivity)
  have z : p ≤ 8*(classes p).card*2^(p-1).primeFactors.card := by omega
  calc
    _ ≤ 2*(8*(classes p).card*2^(p-1).primeFactors.card) := Nat.mul_le_mul_left _ z
    _ = 16*2^(p-1).primeFactors.card*(classes p).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ m

#print axioms bound

end
end Proofs.Beal.VariableOrbitNearSupport
