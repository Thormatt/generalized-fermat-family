module

public import Proofs.Beal.VariableOrbitCancelLow
import Mathlib.Tactic

/-! # The small-order cost at a fixed prime in the full square -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelInterval
noncomputable section

open Finset
open scoped Classical
open VariableOrbitCancelLow (low)
open VariableOrbitCancelTail (Wide)
set_option maxHeartbeats 1200000

variable {X v p : ℕ}

theorem large (big : 2≤v) (scale : v^32 ≤ X) (cut : X ≤ v^2*p) :
    v^5+1 < p := by
  by_contra! small
  have h : v^32 < v^32 := calc
    _ ≤ v^2*p := scale.trans cut
    _ ≤ v^2*(v*v^5) := by
      have t : 0<v^5 := by positivity
      have m := Nat.mul_le_mul_right (v^5) big
      exact Nat.mul_le_mul_left _ (by omega)
    _ = v^8 := by ring
    _ < _ := pow_lt_pow_right₀ (by omega) (by decide)
  exact h.false

theorem bound [hp : Fact p.Prime] (big : 2≤v) (scale : v^32 ≤ X)
    (cut : X ≤ v^2*p) (hi : p≤X) (few : (p-1).divisors.card ≤ v)
    (Q : Finset ℕ) (rangeQ : ∀ q ∈ Q, q.Prime ∧ q ≤ X) :
    v^2 * #{q ∈ Q | ¬Wide X v p q} ≤ X := by
  have pos : 0<v := by omega
  have strong := large big scale cut
  have gt : 2<p := by
    have : 0<v^5 := by positivity
    omega
  let B := {q ∈ Q | q ≠ p ∧ v^5*orderOf (q:ZMod p) < p}
  have block (q : ℕ) (hq : q ∈ B) : 0<q ∧ q ≤ 0+X := by
    obtain ⟨pr,le⟩ := rangeQ q (mem_filter.mp hq).1
    exact ⟨pr.pos,by omega⟩
  have sub (q : ℕ) (hq : q ∈ B) : (q:ZMod p) ∈ low v p := by
    obtain ⟨mem,ne,h⟩ := mem_filter.mp hq
    exact VariableOrbitCancelLow.mem ((Nat.coprime_primes (rangeQ q mem).1 hp.out).mpr ne) h
  have count := VariableOrbitMassInterval.bound B (low v p) block sub
  have cost : v^4*B.card ≤ 2*X := by
    apply Nat.le_of_mul_le_mul_right _ hp.out.pos
    calc
      _ = B.card*p*v^4 := by ring
      _ ≤ (X+p)*(low v p).card*v^4 := Nat.mul_le_mul_right _ count
      _ = (X+p)*(v^4*(low v p).card) := by ring
      _ ≤ (X+X)*p := Nat.mul_le_mul (Nat.add_le_add_left hi _)
        (VariableOrbitCancelLow.bound pos few)
      _ = _ := by ring
  have cover : {q ∈ Q | ¬Wide X v p q} ⊆ insert 2 (insert p B) := by
    intro q hq
    obtain ⟨mem,bad⟩ := mem_filter.mp hq
    have pr := (rangeQ q mem).1
    by_cases two : q = 2
    · exact mem_insert.mpr (Or.inl two)
    apply mem_insert_of_mem
    by_cases eq : q=p
    · exact mem_insert.mpr (Or.inl eq)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem,eq,lt_of_not_ge fun le => ?_⟩)
    refine bad ⟨hp,⟨pr⟩,gt,lt_of_le_of_ne pr.two_le (Ne.symm two),Ne.symm eq,strong,?_,le⟩
    exact cut.trans ((Nat.mul_le_mul_left (v^2) le).trans_eq
      (by rw [←mul_assoc,←pow_add]))
  have inc : #{q ∈ Q | ¬Wide X v p q} ≤ B.card+1+1 :=
    (card_le_card cover).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_insert_le ..) 1))
  have four : v^4 ≤ X := (Nat.pow_le_pow_right pos (by decide : 4≤32)).trans scale
  apply Nat.le_of_mul_le_mul_left _ (show 0<v^2 by positivity)
  calc
    _ ≤ v^2 * (v^2 * (B.card+1+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ inc)
    _ = v^4*B.card+v^4+v^4 := by ring
    _ ≤ 4*X := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big 2)

#print axioms large
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelInterval
