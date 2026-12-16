module

public import Proofs.Beal.VariableOrbitOddMomentSpecial
import Mathlib.Tactic

/-! # Splitting off the full q-part of p − 1 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentFactor

variable {p q : ℕ} [hq : Fact q.Prime]

theorem powers (hp : 1<p) (he : (p:ZMod q)=1) :
    ∃ H n : ℕ, 0<H ∧ ¬q∣H ∧ p=H*q^(n+1)+1 := by
  have h : q ∣ p-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.le,he,Nat.cast_one,sub_self]
  obtain ⟨r,H,hn,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show p-1≠0 by omega) q hq.out.ne_one
  cases r with
  | zero => rw [pow_zero,one_mul] at eq; exact False.elim (hn (eq ▸ h))
  | succ n =>
    have nz : H≠0 := fun e => hn (by rw [e]; exact dvd_zero _)
    exact ⟨H,n,Nat.pos_of_ne_zero nz,hn,by rw [mul_comm H,←eq]; omega⟩

theorem adaptive (hp : 1<p) (hl : 2<q) (he : (p:ZMod q)=1) :
    ∃ H a : ℕ, 0<H ∧ 2<a ∧ ¬q∣H ∧ p=H*a+1 ∧ q∣a ∧ Odd a := by
  obtain ⟨n,a,na,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show p-1≠0 by omega) 2 (by decide)
  have nh : ¬q∣2^n := fun e => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hl
    (hq.out.dvd_of_dvd_pow e)
  have h : q ∣ p-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.le,he,Nat.cast_one,sub_self]
  rw [eq] at h
  have ha := (hq.out.dvd_mul.mp h).resolve_left nh
  have az : 0<a := Nat.pos_of_ne_zero (fun e => na (by rw [e]; exact dvd_zero _))
  exact ⟨2^n,a,by positivity,lt_of_lt_of_le hl (Nat.le_of_dvd az ha),nh,
    by omega,ha,by rw [Nat.odd_iff]; omega⟩

#print axioms powers
#print axioms adaptive

end Proofs.Beal.VariableOrbitOddMomentFactor
