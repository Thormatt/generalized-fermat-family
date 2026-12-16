module

public import Proofs.Beal.VariableOrbitOddMomentVariable
import Mathlib.Tactic

/-! # The two-primary cut for the alternating digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentPrimary
open Finset VariableOrbitOddMomentFloor VariableOrbitOddMomentPower
noncomputable section
set_option maxHeartbeats 900000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (d : ZMod q)

def alt (d : ZMod q) (n : ℕ) : ZMod q := d*(-1)^n

omit hp in
theorem alternating (op : Odd p) : Anti p (alt d) := by
  intro i hi
  have a : (-1:ZMod q)^(p-i) = -((-1)^i) := by
    apply mul_right_cancel₀ (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))
    rw [←pow_add,Nat.sub_add_cancel (mem_Ico.mp hi).2.le,op.neg_one_pow,neg_mul,←mul_pow]
    simp
  rw [alt,alt,a,mul_neg]

theorem partial_sum (m : ℕ) : 2*pre (alt d) m = d*((-1)^m-1) := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    unfold pre at *
    rw [sum_Ico_succ_top (Nat.succ_pos m),mul_add,ih,alt,pow_succ]
    ring

omit hp in
theorem value {H a : ℕ} (eq : p=2*H*a+1) (ha : Odd a) :
    2*cuts (alt d) p (2*H) = (H:ZMod q)*(-2*d) := by
  rw [VariableOrbitOddMomentVariable.simple eq,
    VariableOrbitOddMomentVariable.rectangle,mul_sum]
  have e (t : ℕ) :
      2*(∑ b ∈ range 2, pre (alt d) (a*(2*t+b))) = -2*d := by
    rw [sum_range_succ,sum_range_one,mul_add,partial_sum,partial_sum,
      pow_mul,ha.neg_one_pow,pow_mul,ha.neg_one_pow,Nat.add_zero,pow_succ,pow_mul]
    simp
    ring
  simp only [e,sum_const,card_range,nsmul_eq_mul]

theorem kill (lt : q<p) (hl : 2<q) (h : Test p (alt d)) : d=0 := by
  have op := hp.out.odd_of_ne_two (by omega)
  have pd := Nat.odd_iff.mp op
  obtain ⟨n,a,na,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show p-1≠0 by omega) 2 (by decide)
  have ha : Odd a := by rw [Nat.odd_iff]; omega
  cases n with
  | zero => rw [pow_zero,one_mul] at eq; omega
  | succ n =>
    rw [pow_succ'] at eq
    have pe : p=2*2^n*a+1 := by omega
    have pos : 0<2*2^n := by positivity
    have small : 2*2^n<p := by
      have nz : 0<a := by omega
      nlinarith
    have cop := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pos small)).symm
    have t := value d pe ha
    rw [cut_zero hl (alternating d op) h lt pos cop,mul_zero,Nat.cast_pow,Nat.cast_ofNat] at t
    have nz : (2:ZMod q)≠0 := by
      rw [←Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hl
    exact (mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left
      (pow_ne_zero n nz))).resolve_left (neg_ne_zero.mpr nz)

#print axioms value
#print axioms kill

end
end Proofs.Beal.VariableOrbitOddMomentPrimary
