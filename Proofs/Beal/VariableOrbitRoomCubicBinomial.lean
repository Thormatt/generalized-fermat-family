module

public import Proofs.Beal.VariableOrbitRayShiftBinomial
import Mathlib.Tactic

/-! # Third-order control of a qth power at positive depth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicBinomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitRayShiftBinomial (P expansion entry entry_spec)

variable {q : ℕ} [hq : Fact q.Prime] {R : Type*} [CommRing R]

theorem coefficients (large : 7≤q) :
    2*entry q 2 = q-1 ∧ 6*entry q 3 = (q-2)*(q-1) := by
  constructor
  · apply Nat.mul_left_cancel hq.out.pos
    rw [mul_left_comm,entry_spec (mem_Ico.mpr (by omega : 1≤2 ∧ 2<q))]
    have e := Nat.descFactorial_eq_factorial_mul_choose q 2
    rw [show Nat.factorial 2=2 by decide] at e
    rw [←e]
    simp [Nat.descFactorial_succ,mul_comm]
  · apply Nat.mul_left_cancel hq.out.pos
    rw [mul_left_comm,entry_spec (mem_Ico.mpr (by omega : 1≤3 ∧ 3<q)),
      show 6 = Nat.factorial 3 by decide,←Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ,mul_comm,mul_assoc]

theorem residues {K : Type*} [Field K] [CharP K q] (large : 7≤q) :
    2*(entry q 2 : K) = -1 ∧ 6*(entry q 3 : K) = 2 := by
  obtain ⟨a,b⟩ := coefficients large
  have e := congrArg (Nat.cast : ℕ → K) a
  have f := congrArg (Nat.cast : ℕ → K) b
  simp only [Nat.cast_mul,Nat.cast_sub hq.out.one_le,Nat.cast_sub hq.out.two_le,Nat.cast_one,
    Nat.cast_ofNat,CharP.cast_eq_zero K q,zero_sub,neg_mul_neg,mul_one] at e f
  exact ⟨e,f⟩

theorem tail (large : 7≤q) (d y : R) :
    ∃ a : R, P q (d*y) =
      d*y+(entry q 2:R)*(d*y)^2+(entry q 3:R)*(d*y)^3 + d^4*a := by
  have dv : d^4 ∣ ∑ i ∈ Ico 4 q, (entry q i:R)*(d*y)^i := by
    apply Finset.dvd_sum
    intro i hi
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (mem_Ico.mp hi).1) _) _
  obtain ⟨a,ha⟩ := dv
  refine ⟨a,?_⟩
  have e : entry q 1=1 := by simp [entry,Nat.div_self hq.out.pos]
  rw [P,←sum_Ico_consecutive _ (by decide : 1≤4) (by omega : 4≤q),ha]
  rw [show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide]
  simp [e,add_assoc]

theorem power (large : 7≤q) {d : R} (hd : (q:R)∣d) (y : R) :
    ∃ a : R, (1+d*y)^q = 1+q*d*(y+d*(entry q 2:R)*y^2 +
        d^2*(entry q 3:R)*y^3 + q*d^2*a) := by
  have dv : (q:R)^2*d^3 ∣ (d*y)^q := by
    rw [mul_pow]
    apply dvd_mul_of_dvd_left
    exact (mul_dvd_mul (pow_dvd_pow_of_dvd hd 2) dvd_rfl).trans
      (by rw [←pow_add]; exact pow_dvd_pow _ (by omega))
  obtain ⟨a,ha⟩ := dv
  obtain ⟨b,hb⟩ := tail large d y
  obtain ⟨t,ht⟩ := hd
  refine ⟨a+t*b,?_⟩
  rw [expansion,ha,hb,ht]
  ring

#print axioms residues
#print axioms power

end
end Proofs.Beal.VariableOrbitRoomCubicBinomial
