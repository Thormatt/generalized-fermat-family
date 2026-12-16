module

public import Proofs.Beal.VariableOrbitNearInitial
public import Proofs.Beal.VariableOrbitNearOrders
public import Proofs.Beal.VariableOrbitMassInitial
import Mathlib.Tactic

/-! # The remaining cost after setting aside small Frobenius orders -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearCost
noncomputable section

open Finset
open scoped Classical
open VariableOrbitNearInitial (k upper small)
open VariableOrbitBridgePrimes (allBox)
open VariableOrbitReverseRange (Initial)
variable {p u t D : ℕ}

theorem budget (le : u≤t) (few : D ≤ u) :
    u^5*(8*(k t u+1)^2*u^8*D) ≤ 32*t^104 := by
  calc
    _ ≤ u^5*(8*(k t u+1)^2*u^8*u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ few)
    _ = 8*((k t u+1)*u^7)^2 := by ring
    _ ≤ 8*(2*t^52)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper le) 2)
    _ = _ := by ring

theorem bound [Fact p.Prime] (big : 3≤t) (le : u≤t) (mem : p ∈ allBox (t^64))
    (few : ((p-1)/2).divisors.card ≤ u) (S : Finset ℕ) (incl : S ⊆ allBox (t^104))
    (ord : ∀ q ∈ S, p-1 ≤ u^8 * orderOf (q : ZMod (p-1))) :
    u^5 * #{q ∈ S | ∃ _ : Fact q.Prime, ¬ Initial p q (2*k t u+1)} ≤ 32*t^104 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  have large : 2<p := by have := Nat.le_self_pow (by decide : 64≠0) t; omega
  have low := hi.trans (VariableOrbitNearOrders.compare (by omega))
  have gt (q : ℕ) (h : q ∈ S) : t^104<q := (mem_Ioc.mp (mem_filter.mp (incl h)).1).1
  exact (Nat.mul_le_mul_left _ (VariableOrbitMassInitial.bound (k t u) large S
    (fun q h => low.trans_lt (gt q h)) (fun q h => small big (gt q h)) ord)).trans
    (budget le few)

#print axioms budget
#print axioms bound

end
end Proofs.Beal.VariableOrbitNearCost
