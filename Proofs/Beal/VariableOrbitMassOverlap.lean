module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Comparing the product with the least common multiple using pairwise overlaps -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassOverlap

open Finset

variable {ι : Type*} {s : Finset ι} {f : ι → ℕ} {a M x : ℕ}

private theorem gcd_product (pos : 0 < x) (small : ∀ i ∈ s, Nat.gcd x (f i) ≤ M) :
    Nat.gcd x (∏ i ∈ s, f i) ≤ M^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have d : Nat.gcd x (f i * ∏ j ∈ s, f j) ∣
        Nat.gcd x (f i) * Nat.gcd x (∏ j ∈ s, f j) :=
      gcd_mul_dvd_mul_gcd x (f i) _
    apply (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ pos)
      (Nat.gcd_pos_of_pos_left _ pos)) d).trans
    exact Nat.mul_le_mul (small i (mem_insert_self ..))
      (ih fun j hj => small j (mem_insert_of_mem hj))

private theorem gcd_lcm (pos : 0 < x) (small : ∀ i ∈ s, Nat.gcd x (f i) ≤ M) :
    Nat.gcd x (s.lcm f) ≤ M^s.card := by
  have l : s.lcm f ∣ ∏ i ∈ s, f i := Finset.lcm_dvd fun i hi => dvd_prod_of_mem f hi
  have d : Nat.gcd x (s.lcm f) ∣ Nat.gcd x (∏ i ∈ s, f i) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans l)
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) d).trans (gcd_product pos small)

theorem bound (few : s.card ≤ a) (big : 0 < M) (pos : ∀ i ∈ s, 0 < f i)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.gcd (f i) (f j) ≤ M) :
    (∏ i ∈ s, f i) ≤ M^(a*s.card) * s.lcm f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at few
    have le : s.card ≤ a := by omega
    have prev := ih le (fun j hj => pos j (mem_insert_of_mem hj))
      (fun j hj k hk => pairs j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have b : Nat.gcd (f i) (s.lcm f) ≤ M^a := by
      refine (gcd_lcm (s:=s) (f:=f) (pos i (mem_insert_self ..)) ?_).trans
        (Nat.pow_le_pow_right big le)
      exact fun j hj => pairs i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,pow_add,lcm_insert]
    change _ ≤ _ * Nat.lcm (f i) (s.lcm f)
    calc
      _ ≤ f i * (M^(a*s.card)*s.lcm f) := Nat.mul_le_mul_left _ prev
      _ = M^(a*s.card)*(f i*s.lcm f) := by ring
      _ = M^(a*s.card)*Nat.gcd (f i) (s.lcm f)*Nat.lcm (f i) (s.lcm f) := by
        rw [Nat.mul_assoc,Nat.gcd_mul_lcm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)

#print axioms bound

end Proofs.Beal.VariableOrbitMassOverlap
