module

public import Proofs.Beal.VariableOrbitReverseClass
import Mathlib.Tactic

/-! # Uniform size of the set of active residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeClasses
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open VariableOrbitReverseClass (classes)
open VariableOrbitReverseDivisors (totient)

theorem growth (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0<n → (2^n.primeFactors.card)^k ≤ C*n := by
  refine ⟨(2^(2^k))^k,?_⟩
  intro n pos
  let S := n.primeFactors.filter (· < 2^k)
  let T := n.primeFactors.filter (fun p => ¬p < 2^k)
  have split : S.card + T.card = n.primeFactors.card :=
    card_filter_add_card_filter_not (· < 2^k)
  have small : S.card ≤ 2^k :=
    (card_le_card (show S ⊆ range (2^k) from fun _ h =>
      mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have large : (2^T.card)^k ≤ n := calc
    _ = ∏ _ ∈ T, 2^k := by rw [prod_const, ← pow_mul, mul_comm, pow_mul]
    _ ≤ ∏ p ∈ T, p := prod_le_prod fun _ h => le_of_not_gt (mem_filter.mp h).2
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        (fun _ h _ => Nat.pos_of_mem_primeFactors h)
    _ ≤ n := Nat.le_of_dvd pos n.prod_primeFactors_dvd
  rw [← split, pow_add, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _) large

theorem bound : ∀ᶠ t : ℕ in atTop, ∀ p : ℕ, ∀ [Fact p.Prime],
    t^64 < p → p ≤ 2*t^64 → p%4=3 → p ≤ t^2*(classes p).card := by
  obtain ⟨C,hC⟩ := growth 65
  obtain ⟨N,hN⟩ := eventually_atTop.mp VariableOrbitReverseScale.eventual
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (C*2),
    eventually_ge_atTop N] with t big h ht
  intro p hp lo hi mod
  have high := (Nat.le_self_pow (by decide : 64≠0) t).trans lo.le
  obtain ⟨large,bd⟩ := hN p (ht.trans high)
  have pos : 0<p-1 := by omega
  have m : 2^(p-1).primeFactors.card ≤ t := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 65≠0)).mp
    calc
      _ ≤ C*(p-1) := hC _ pos
      _ ≤ C*(2*t^64) := Nat.mul_le_mul_left _ (by omega)
      _ = C*2*t^64 := (Nat.mul_assoc ..).symm
      _ ≤ t*t^64 := Nat.mul_le_mul_right _ h
      _ = t^65 := (pow_succ' _ _).symm
  have w := VariableOrbitReverseClass.count large mod bd
  have u := (totient pos).trans (Nat.mul_le_mul_left _ m)
  have v := Nat.mul_lt_mul_of_pos_right w (show 0<t by omega)
  have z : p ≤ 8*(classes p).card*t := by omega
  rw [mul_right_comm 8] at z
  rw [pow_two]
  exact z.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big))

#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgeClasses
