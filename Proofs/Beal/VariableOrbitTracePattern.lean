module

public import Proofs.Beal.VariableOrbitChainSign
import Mathlib.Tactic

/-! # Independent quadratic signs at every prime strictly between q/2 and q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTracePattern
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitChainSign (Avoid)
variable {q i p : ℕ} {u : Finset ℕ}

def band (q : ℕ) : Finset ℕ :=
  (range q).filter (fun i => Nat.Prime i ∧ q<2*i)

theorem mem : i ∈ band q ↔ i<q ∧ i.Prime ∧ q<2*i := by simp [band]

def signChoice (i : ℕ) : ZMod i :=
  if h : i.Prime ∧ 3 < i then
    let _ : Fact i.Prime := ⟨h.1⟩
    Classical.choose (VariableOrbitChainSign.choose h.2)
  else 1

def target (u : Finset ℕ) (i : ℕ) : ZMod i :=
  if i ∈ u then signChoice i else 1

def Pattern (q p : ℕ) (u : Finset ℕ) : Prop :=
  p%8=7 ∧ q-1∣p+1 ∧ ∀ i : ℕ, i.Prime → i<q → -(p:ZMod i)=target u i

variable (large : 7≤q) (sub : u⊆band q)
include large sub

theorem selected (hi : i ∈ u) [Fact i.Prime] :
    Avoid (target u i) ∧ quadraticChar (ZMod i) (target u i) = -1 := by
  obtain ⟨_,pr,b⟩ := mem.mp (sub hi)
  have h : i.Prime ∧ 3 < i := ⟨pr,by omega⟩
  rw [target,ite_eq_left hi,signChoice,dite_eq_left h]
  exact Classical.choose_spec (VariableOrbitChainSign.choose h.2)

theorem nonzero [Fact i.Prime] : target u i ≠ 0 := by
  by_cases hi : i ∈ u
  · exact (selected large sub hi).1.1
  rw [target,ite_eq_right hi]
  exact one_ne_zero

variable [hp : Fact p.Prime] (s : Pattern q p u)
include s

theorem prime (pr : i.Prime) (lt : i<q) :
    legendreSym p i = if i ∈ u then -1 else 1 := by
  have v := s.1
  by_cases two : i=2
  · subst i
    have ne : 2 ∉ u := fun h => by have := (mem.mp (sub h)).2.2; omega
    rw [ite_eq_right ne,VariableOrbitPrimeSigns.two v]
  let _ : Fact i.Prime := ⟨pr⟩
  rw [VariableOrbitPrimeSigns.flip (by omega) two,legendreSym,Int.cast_neg,Int.cast_natCast,
    s.2.2 i pr lt]
  by_cases h : i ∈ u
  · rw [ite_eq_left h,(selected large sub h).2]
  rw [ite_eq_right h,target,ite_eq_right h,map_one]

theorem ordinary (i : ℕ) (pos : 0 < i) (lt : i<q) (avoid : ∀ j ∈ u, ¬j∣i) :
    legendreSym p i=1 := by
  induction i using Nat.recOnMul with
  | zero => omega
  | one => rw [Nat.cast_one,legendreSym.at_one]
  | prime i hi =>
    rw [prime large sub s hi lt,ite_eq_right (fun h => avoid i h (dvd_refl i))]
  | mul a b ia ib =>
    have ha : 0<a := Nat.pos_of_mul_pos_right pos
    have hb : 0<b := Nat.pos_of_mul_pos_left pos
    rw [Nat.cast_mul,legendreSym.mul,
      ia ha (lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) lt)
        (fun j hj d => avoid j hj (dvd_mul_of_dvd_left d b)),
      ib hb (lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha) lt)
        (fun j hj d => avoid j hj (dvd_mul_of_dvd_right d a)),one_mul]

theorem values (i : ℕ) (pos : 0 < i) (lt : i<q) :
    legendreSym p i = if i ∈ u then -1 else 1 := by
  by_cases h : i ∈ u
  · exact prime large sub s (mem.mp (sub h)).2.1 lt
  rw [ite_eq_right h]
  apply ordinary large sub s i pos lt
  rintro j hj ⟨k,rfl⟩
  obtain ⟨_,pr,b⟩ := mem.mp (sub hj)
  have l : k < 2 := (Nat.mul_lt_mul_left pr.pos).mp (by rw [mul_comm j 2];exact lt.trans b)
  have a : 0<k := Nat.pos_of_mul_pos_left pos
  rw [show k=1 by omega,mul_one] at h
  exact h hj

#print axioms selected
#print axioms prime
#print axioms values

end
end Proofs.Beal.VariableOrbitTracePattern
