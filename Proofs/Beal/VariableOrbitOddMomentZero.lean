module

public import Proofs.Beal.VariableOrbitOddMomentThreshold
public import Proofs.Beal.VariableOrbitOddMomentOffsets
import Mathlib.Tactic

/-! # The endpoint correction when the conductor is one less than a product -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentZero
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentCycle
variable {p q m A u x y a b : ℕ} (P : ℕ → ZMod q)
local notation "L" => (q*(q-1))
local notation "Q" => (q-1)

theorem rem (u n : ℕ) : V q P u (n%Q) = V q P u n := by simp [V]

theorem change_x (pos : 1<q) (s : Bool) (e : x ≡ y [MOD Q]) :
    term q P s A u x = term q P s A u y := by
  have h : v q s A u x = v q s A u y := by
    cases s
    · have c := (e.add_right 1).add_right Q
      exact c.sub (by have := Nat.mod_lt (u*A) (by omega : 0<Q);omega)
        (by have := Nat.mod_lt (u*A) (by omega : 0<Q);omega) (Nat.ModEq.refl _)
    simp [v,show x%Q=y%Q from e]
  simp only [term,h]

theorem offset_zero (pos : 1<q) (hm : 0<m) :
    offset q false a m 0 0 = Q-1 := by
  simp only [offset,Bool.false_eq_true,↓reduceIte,mul_zero,zero_add]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm,Nat.mul_sub,mul_one]
    omega
  rw [Nat.sub_add_cancel (by omega : 1≤Q),mul_comm]
  exact Nat.sub_lt (Nat.mul_pos (by omega) hm) (by decide)

theorem endpoint (pos : 1<q) (bal : Balanced P) (s : Bool)
    (eq : p+(if s then 0 else 1)=q*A+(if s then 1 else 0))
    (zero : P 0=0) (neg : P (L-1)=0) (tie : P ((p-1)%L)=P (p%L)) :
    term q P s A 0 (Q-1) = term q P s A 0 0 := by
  have hL : 0<L := Nat.mul_pos (by omega) (by omega)
  have hQ : 0<Q := by omega
  have e : (Q-1)%Q=Q-1 := Nat.mod_eq_of_lt (by omega)
  cases s
  · have c : v q false A 0 (Q-1) = 0 := by
      simp only [v,Bool.false_eq_true,↓reduceIte,zero_mul,Nat.zero_mod,Nat.sub_zero,
        Nat.sub_add_cancel hQ,Nat.add_mod_right,Nat.mod_self]
    have d : v q false A 0 0 = 1%Q := by simp [v]
    simp only [term,Bool.false_eq_true,↓reduceIte,zero_add,c,d,rem]
    rw [show 1=0+1 from rfl,VariableOrbitOddMomentCycle.next P pos bal,
      VariableOrbitOddMomentCycle.next P pos bal]
    simp [seq,zero,Nat.mod_eq_of_lt (show L-1<L by omega),neg]
  change p=q*A+1 at eq
  have c : v q true A 0 (Q-1) = (A+1)%Q := by
    simp only [v,↓reduceIte,zero_add,one_mul,e]
    rw [show A+Q-(Q-1)=A+1 by omega]
  have d : v q true A 0 0 = A%Q := by simp [v]
  have tie' : seq P 0 A = seq P 1 A := by
    subst p
    simpa [seq] using tie
  simp only [term,↓reduceIte,zero_add,c,d,rem]
  rw [VariableOrbitOddMomentCycle.next P pos bal,VariableOrbitOddMomentCycle.next P pos bal,tie']
  abel

#print axioms change_x
#print axioms endpoint

end
end Proofs.Beal.VariableOrbitOddMomentZero
