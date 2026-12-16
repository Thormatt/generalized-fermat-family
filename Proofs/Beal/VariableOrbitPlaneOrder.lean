module

public import Proofs.Beal.VariableOrbitNearOrders
import Mathlib.Tactic

/-! # Prime divisors of the conductor group order and small Frobenius orders -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitMassResidues (low)

theorem bound {X n v : ℕ} (pos : 0<n) (le : n≤X) (large : 2≤v) (scale : v^32≤X)
    (few : ∀ d : ℕ, d ≤ X → d.divisors.card ≤ v)
    (good : n ≤ v * Monoid.exponent (ZMod n)ˣ)
    (S : Finset ℕ) (rangeS : ∀ q ∈ S, q.Prime ∧ q≤X) :
    v^6 * #{q ∈ S | v^8 * orderOf ((q:ℕ) : ZMod n) < n} ≤ 3*X := by
  let _ : NeZero n := ⟨pos.ne'⟩
  let B := {q ∈ S | v^8 * orderOf ((q:ℕ) : ZMod n) < n}
  let T := B \ n.divisors
  have block (q : ℕ) (hq : q ∈ T) : 0 < q ∧ q ≤ 0+X := by
    obtain ⟨pr,h⟩ := rangeS q (mem_filter.mp (mem_sdiff.mp hq).1).1
    exact ⟨pr.pos,by omega⟩
  have sub (q : ℕ) (hq : q ∈ T) : (q : ZMod n) ∈ low v n := by
    obtain ⟨hb,nd⟩ := mem_sdiff.mp hq
    obtain ⟨mem,bad⟩ := mem_filter.mp hb
    exact VariableOrbitMassResidues.mem
      ((rangeS q mem).1.coprime_iff_not_dvd.mpr fun dvd =>
        nd (Nat.mem_divisors.mpr ⟨dvd,pos.ne'⟩)) bad
  have count := VariableOrbitMassInterval.bound T (low v n) block sub
  have small := VariableOrbitMassResidues.bound (by omega : 0<v) good
    (few _ ((VariableOrbitMassResidues.exponent n).trans le))
  have costs : v^6*T.card ≤ 2*X := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = T.card*n*v^6 := by ring
      _ ≤ (X+n)*(low v n).card*v^6 := Nat.mul_le_mul_right _ count
      _ = (X+n)*(v^6*(low v n).card) := by ring
      _ ≤ (X+X)*n := Nat.mul_le_mul (Nat.add_le_add_left le _) small
      _ = _ := by ring
  have cover : B ⊆ T ∪ n.divisors := by
    intro q hq
    by_cases d : q ∈ n.divisors
    · exact mem_union_right _ d
    exact mem_union_left _ (mem_sdiff.mpr ⟨hq,d⟩)
  have divs : v^6*n.divisors.card ≤ X := calc
    _ ≤ v^6*v := Nat.mul_le_mul_left _ (few _ le)
    _ = v^7 := by ring
    _ ≤ v^32 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := scale
  refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  omega

#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneOrder
