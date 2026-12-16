module

public import Proofs.Beal.VariableOrbitOddMomentFactor
import Mathlib.Tactic

/-! # A variable multiplier with two consecutive floor values -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentVariable
open Finset VariableOrbitOddMomentFloor
set_option maxHeartbeats 800000

theorem rectangle {R : Type*} [AddCommMonoid R] (f : ℕ → R) (H m : ℕ) :
    ∑ j ∈ range (m*H), f j = ∑ t ∈ range H, ∑ b ∈ range m, f (m*t+b) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ (f:=fun t => ∑ b ∈ range m, f (m*t+b))]

variable {p H a t : ℕ}

theorem even (eq : p=H*a+1) (ht : t<H) : p*(2*t)/(2*H)=a*t := by
  subst p
  apply Nat.div_eq_of_lt_le
  · nlinarith
  · nlinarith

theorem odd (eq : p=H*a+1) (ht : t<H) (ha : Odd a) :
    p*(2*t+1)/(2*H)=a*t+a/2 ∨ p*(2*t+1)/(2*H)=a*t+a/2+1 := by
  obtain ⟨u,hu⟩ := ha
  subst p a
  rw [show (2*u+1)/2=u by omega]
  by_cases b : 2*t+1<H
  · left
    apply Nat.div_eq_of_lt_le <;> nlinarith
  · right
    apply Nat.div_eq_of_lt_le <;> nlinarith

theorem from_zero {q : ℕ} [Fact q.Prime] (f : ℕ → ZMod q) (p k : ℕ) :
    cuts f p k = ∑ j ∈ range k, pre f (p*j/k) := by
  by_cases hk : 1 ≤ k
  · rw [cuts,sum_Ico_eq_sub _ hk,sum_range_one]
    simp [pre]
  · simp [cuts,show k=0 by omega]

theorem simple {q : ℕ} [Fact q.Prime] (eq : p=H*a+1) (f : ℕ → ZMod q) :
    cuts f p H = ∑ t ∈ range H, pre f (a*t) := by
  subst p
  rw [from_zero]
  apply sum_congr rfl
  intro t ht
  congr 1
  have h := mem_range.mp ht
  apply Nat.div_eq_of_lt_le <;> nlinarith

#print axioms rectangle
#print axioms even
#print axioms odd
#print axioms simple

end Proofs.Beal.VariableOrbitOddMomentVariable
