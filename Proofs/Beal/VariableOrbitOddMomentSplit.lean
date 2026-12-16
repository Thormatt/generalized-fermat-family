module

public import Proofs.Beal.VariableOrbitOddMomentVariable
import Mathlib.Tactic

/-! # Column floors for a variable cut at a multiple of the cofactor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSplit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q A T b t : ℕ}

theorem column (hT : 0<T) :
    p*(T*t+b)/(T*A) = (p*t+p*b/T)/A := by
  rw [←Nat.div_div_eq_div_mul,show p*(T*t+b) = p*b+T*(p*t) by ring,
    Nat.add_mul_div_left _ _ hT,add_comm (p*b/T)]

theorem between (hT : 0<T) (hb : b<T) (eq : p=q*A+1) :
    q*b/T*A ≤ p*b/T ∧ p*b/T ≤ (q*b/T+1)*A := by
  have l := Nat.div_mul_le_self (q*b) T
  have r : q*b < (q*b/T+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)
  rw [Nat.le_div_iff_mul_le hT]
  subst p
  constructor
  · nlinarith [Nat.mul_le_mul_right A l]
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hT]
  nlinarith [Nat.mul_le_mul_right A r.le]

theorem below (hT : 0<T) (hb : b<T) (eq : p+1=q*A) :
    q*b/T*A ≤ p*b/T+1 ∧ p*b/T < (q*b/T+1)*A := by
  have l := Nat.div_mul_le_self (q*b) T
  have r : q*b < (q*b/T+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)
  have a : 0<A := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have e := congrArg (· * b) eq
  constructor
  · by_contra! bad
    have z := Nat.mul_le_mul_right T bad
    have y : p*b < (p*b/T+1)*T := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)
    nlinarith [Nat.mul_le_mul_right A l]
  rw [Nat.div_lt_iff_lt_mul hT]
  nlinarith [Nat.mul_lt_mul_of_pos_right r a]

theorem split_up (hT : 0<T) (hb : b<T) (ht : t<A) (eq : p=q*A+1) :
    p*(T*t+b)/(T*A) = if t<(q*b/T+1)*A-p*b/T then q*t+q*b/T else q*t+q*b/T+1 := by
  rw [column hT]
  have z := between hT hb eq
  have e := congrArg (· * t) eq
  split
  · rename_i h
    have lt : t+p*b/T < (q*b/T+1)*A := by omega
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rename_i h
  have ge : (q*b/T+1)*A ≤ t+p*b/T := by omega
  apply Nat.div_eq_of_lt_le <;> nlinarith

theorem split_down (hT : 0<T) (hb : b<T) (ht : t<A) (eq : p+1=q*A) :
    p*(T*t+b)/(T*A)+1 = if t<p*b/T+1-q*b/T*A then q*t+q*b/T+1 else q*t+q*b/T := by
  rw [column hT]
  have z := below hT hb eq
  have e := congrArg (· * t) eq
  split
  · rename_i h
    have lt : t+q*b/T*A < p*b/T+1 := by omega
    congr 1
    apply Nat.div_eq_of_lt_le <;> nlinarith
  rename_i h
  have ge : p*b/T+1 ≤ t+q*b/T*A := by omega
  have nz : 0<q*t+q*b/T := by
    by_contra! low
    have zero := Nat.mul_le_mul_right A low
    nlinarith [Nat.zero_le (p*t), Nat.zero_le (p*b/T)]
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero nz.ne'
  rw [ek]
  apply congrArg Nat.succ
  apply Nat.div_eq_of_lt_le <;> nlinarith [congrArg (· * A) ek]

#print axioms split_up
#print axioms split_down

end
end Proofs.Beal.VariableOrbitOddMomentSplit
