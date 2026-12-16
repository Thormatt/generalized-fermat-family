module

public import Proofs.Beal.VariableOrbitOddMomentThreshold
import Mathlib.Tactic

/-! # Sum one column of a cut through its exact transition -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentColumn
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentCycle
open VariableOrbitOddMomentSplit (split_up split_down between below)
open VariableOrbitOddMomentThreshold (combine up down)
variable {p q T A b : ℕ} (P : ℕ → ZMod q)
local notation "L" => (q*(q-1))

theorem column (pos : 1<q) (bal : Balanced P) (hT : 0<T) (hb : b<T) (s : Bool)
    (eq : p+(if s then 0 else 1)=q*A+(if s then 1 else 0)) :
    ∑ t ∈ range A, P (p*(T*t+b)/(T*A)%L) = term q P s A (q*b/T) (p*b/T) := by
  have hL : 0<L := Nat.mul_pos (by omega) (by omega)
  cases s
  · change p+1=q*A at eq
    obtain ⟨l,r⟩ := below hT hb eq
    rw [Nat.succ_mul] at r
    rw [←combine P pos bal (show p*b/T+1-q*b/T*A ≤ A by omega) false (down pos l)]
    apply sum_congr rfl
    intro t ht
    have a := split_down hT hb (mem_range.mp ht) eq
    split <;> rename_i h
    · rw [ite_eq_left h] at a
      exact congrArg (fun i => P (i%L)) (Nat.add_right_cancel a)
    rw [ite_eq_right h] at a
    simp only [Bool.false_eq_true,↓reduceIte,seq]
    rw [Nat.add_sub_assoc hL,←add_assoc,←a,add_assoc, show 1+(L-1)=L by omega,
      Nat.add_mod_right]
  change p=q*A+1 at eq
  obtain ⟨l,r⟩ := between hT hb eq
  have le : (q*b/T+1)*A-p*b/T ≤ A := by rw [Nat.succ_mul]; omega
  rw [←combine P pos bal le true (up pos r)]
  apply sum_congr rfl
  intro t ht
  rw [split_up hT hb (mem_range.mp ht) eq]
  split <;> simp [seq,add_assoc]

#print axioms column

end
end Proofs.Beal.VariableOrbitOddMomentColumn
