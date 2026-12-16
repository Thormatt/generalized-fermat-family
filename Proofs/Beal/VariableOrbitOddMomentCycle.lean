module

public import Proofs.Beal.VariableOrbitOddMomentGrid
import Mathlib.Tactic

/-! # Replacing each complete cycle by its remainder -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentCycle
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid
variable {q : ℕ} (P : ℕ → ZMod q)
local notation "L" => q*(q-1)

def Balanced : Prop := ∀ u<q, ∑ t ∈ range (q-1), P ((q*t+u)%L) = 0

def seq (u t : ℕ) := P ((q*t+u)%L)

theorem step (u t : ℕ) : seq P u (t+(q-1))=seq P u t := by
  simp only [seq,mul_add,add_right_comm (q*t) (q*(q-1)),Nat.add_mod_right]

theorem total (pos : 0<q) (bal : Balanced P) (u : ℕ) :
    ∑ t ∈ range (q-1), seq P u t = 0 := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases h : u<q
    · exact bal u h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have old := ih v (by omega)
    have eq : ∑ t ∈ range (q-1), seq P v (t+1) = ∑ t ∈ range (q-1), seq P v t := by
      have a := sum_range_succ (seq P v) (q-1)
      have e : seq P v (q-1)=seq P v 0 := by simpa using step P v 0
      rw [sum_range_succ',e] at a
      exact add_right_cancel a
    rw [←old,←eq]
    apply sum_congr rfl
    intro i _
    rw [seq,seq,mul_add,mul_one,add_assoc]

theorem V_eq (pos : 1<q) (bal : Balanced P) (u n : ℕ) :
    V q P u n = ∑ t ∈ range n, seq P u t := by
  have st (a b : ℕ) : seq P u (a+b*(q-1)) = seq P u a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.succ_mul,←add_assoc,step,ih]
  have cy (k : ℕ) : ∑ t ∈ range (k*(q-1)), seq P u t = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih,zero_add,←total P (by omega) bal u]
      apply sum_congr rfl
      intro i _
      rw [add_comm,st]
  conv_rhs => rw [←Nat.mod_add_div n (q-1),add_comm,mul_comm (q-1)]
  rw [sum_range_add,cy,zero_add]
  apply sum_congr rfl
  intro i _
  rw [add_comm _ i,st]
  rfl

theorem next (pos : 1<q) (bal : Balanced P) (u n : ℕ) :
    V q P u (n+1) = V q P u n + seq P u n := by
  rw [V_eq P pos bal,V_eq P pos bal,sum_range_succ]

#print axioms V_eq
#print axioms next

end
end Proofs.Beal.VariableOrbitOddMomentCycle
