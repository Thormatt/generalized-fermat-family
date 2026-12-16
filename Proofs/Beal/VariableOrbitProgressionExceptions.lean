module

public import Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Exact scalar exceptions in the negative residue class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionExceptions
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSlope (ScalarTests)
variable {p q : ℕ} [hq : Fact q.Prime] (large : 2<q) (cls : (p:ZMod q)= -1)
local notation "R" => ZMod (q^2)
local notation "F" => (2:R)^(q-1)

def reduction (q : ℕ) : ZMod (q^2) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)

theorem unit {x : R} (h : reduction q x= -1) : IsUnit x :=
  VariableSlope.unit (by rw [←show reduction q = VariableSlope.red q from rfl,h]
                         exact neg_ne_zero.mpr one_ne_zero)

include cls

theorem away : ¬ q ∣ p := by
  rw [←ZMod.natCast_eq_zero_iff,cls]
  exact neg_ne_zero.mpr one_ne_zero

theorem succ : q ∣ p+1 := by
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,cls,neg_add_cancel]

theorem period (x : R) (e : x^q=1) : x^(p+1)=1 :=
  (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one e).trans (succ cls)))

include large

theorem pred : ¬q∣p-1 := by
  have pos : 0<p := Nat.pos_of_ne_zero (fun z => away cls (z ▸ dvd_zero q))
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub pos,Nat.cast_one,cls]
  have ne : (2:ZMod q) ≠ 0 := by
    simpa only [map_ofNat] using VariableSlope.two_red large
  intro e
  exact ne (by linear_combination -e)

theorem lift : (p:R)^q= -1 := by
  have h := VariableSlope.pow_eq (q:=q) (x:=(p:R)) (y:= -1)
    (by rw [map_natCast,map_neg,map_one,cls])
  rw [h,(hq.out.odd_of_ne_two large.ne').neg_pow,one_pow]

theorem axis : (p:R)^(q-1)=1 ↔ (p:R)= -1 := by
  constructor
  · intro e
    have h := lift large cls
    have b : (p:R)^(q-1)*p= -1 := by rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le,h]
    rw [e,one_mul] at b
    exact b
  intro e
  have even : Even (q-1) := by
    obtain ⟨k,hk⟩ := hq.out.odd_of_ne_two large.ne'
    exact ⟨k,by omega⟩
  rw [e,even.neg_pow,one_pow]

theorem powers : ((p:R)^p)^(q-1)= -(p:R) := by
  have e : ((p:R)^(q-1))^q=1 := by
    rw [pow_right_comm,lift large cls]
    have even : Even (q-1) := by
      obtain ⟨k,hk⟩ := hq.out.odd_of_ne_two large.ne'
      exact ⟨k,by omega⟩
    rw [even.neg_pow,one_pow]
  have a := period cls _ e
  have b : (p:R)^(q-1)*p= -1 := by rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le,lift large cls]
  rw [pow_succ _ p] at a
  rw [pow_right_comm]
  linear_combination ((p:R)^(q-1))^p*b-(p:R)*a

theorem diagonal : ((2:R)^(p-1))^(q-1)*F^2=1 := by
  have pos : 0<p := Nat.pos_of_ne_zero (fun z => away cls (z ▸ dvd_zero q))
  rw [pow_right_comm (2:R) (p-1),←pow_add,show p-1+2=p+1 by omega]
  apply period cls
  rw [pow_right_comm]
  exact VariableSlope.qth (VariableSlope.two_red large)

theorem ramified :
    ((2:R)^(p-1)*(p:R)^p)^(q-1)=1 ↔ (p:R)= -(F^2) := by
  rw [mul_pow,powers large cls]
  have d := diagonal large cls
  constructor
  · intro e
    linear_combination -(F^2)*e-(p:R)*d
  intro e
  rw [e,neg_neg,d]

theorem criterion : ScalarTests p q ↔ F≠1 ∧ (p:R)≠ -1 ∧ (p:R)≠ -(F^2) := by
  simp only [Ne,←(axis large cls).not,←(ramified large cls).not]
  constructor
  · intro t
    refine ⟨?_,t.axis,t.ramified⟩
    intro e
    exact t.diagonal (by rw [pow_right_comm,e,one_pow])
  rintro ⟨nw,a,b⟩
  exact ScalarTests.of_nonwieferich large (away cls) (pred large cls) nw a b

#print axioms powers
#print axioms diagonal
#print axioms axis
#print axioms ramified
#print axioms criterion

end
end Proofs.Beal.VariableOrbitProgressionExceptions
