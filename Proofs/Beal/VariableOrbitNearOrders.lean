module

public import Proofs.Beal.VariableOrbitNearDivisors
public import Proofs.Beal.VariableOrbitMassInterval
public import Proofs.Beal.VariableOrbitBridgePrimes
import Mathlib.Tactic

/-! # Small Frobenius orders with a separate parameter for the exceptional fraction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearOrders
noncomputable section

open Filter Finset
open VariableOrbitBridgePrimes (allBox)
open VariableOrbitMassResidues (low)

theorem compare {t : ℕ} (big : 2≤t) : 2*t^64 ≤ t^104 :=
  (Nat.mul_le_mul_right (t^64) (big.trans (Nat.le_self_pow (by decide : 40≠0) t))).trans_eq
    (by ring)

theorem bound (K : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ t : ℕ, 2≤t → t ≤ u^(2*K) →
    ∀ n : ℕ, 0<n → n ≤ 2*t^64 → n ≤ u * Monoid.exponent (ZMod n)ˣ →
    u^6 * #{q ∈ allBox (t^104) | u^8 * orderOf ((q:ℕ) : ZMod n) < n} ≤ 2*t^104 := by
  filter_upwards [eventually_gt_atTop 0,VariableOrbitNearDivisors.small K] with u up few
  intro t big high n pos size large
  let _ : NeZero n := ⟨pos.ne'⟩
  have le := size.trans (compare big)
  let S := {q ∈ allBox (t^104) | u^8 * orderOf ((q:ℕ) : ZMod n) < n}
  have block (q : ℕ) (hq : q ∈ S) : t^104 < q ∧ q ≤ t^104+t^104 := by
    have h := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    rwa [two_mul] at h
  have sub (q : ℕ) (hq : q ∈ S) : (q : ZMod n) ∈ low u n := by
    obtain ⟨mem,bad⟩ := mem_filter.mp hq
    have pr := (mem_filter.mp mem).2
    exact VariableOrbitMassResidues.mem
      (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (le.trans_lt (block q hq).1))) bad
  have count := VariableOrbitMassInterval.bound S (low u n) block sub
  have small := VariableOrbitMassResidues.bound up large
    (few t high _ ((VariableOrbitMassResidues.exponent n).trans size))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = S.card*n*u^6 := by change u^6*S.card*n = _; ring
    _ ≤ (t^104+n)*(low u n).card*u^6 := Nat.mul_le_mul_right _ count
    _ = (t^104+n)*(u^6*(low u n).card) := by ring
    _ ≤ (t^104+t^104)*n := Nat.mul_le_mul (Nat.add_le_add_left le _) small
    _ = _ := by ring

#print axioms compare
#print axioms bound

end
end Proofs.Beal.VariableOrbitNearOrders
