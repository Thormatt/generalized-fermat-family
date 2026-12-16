module

public import Proofs.Beal.VariableOrbitChainSign
public import Proofs.Beal.VariableOrbitSafeTrace
import Mathlib.Tactic

/-! # Choosing the sign of one auxiliary prime to force a nonzero trace -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainMoment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitChainSign (Avoid)
open VariableOrbitSafeTrace (moment)

variable {p p' q ℓ : ℕ} [hp : Fact p.Prime] [hp' : Fact p'.Prime]
  [hq : Fact q.Prime] [hl : Fact ℓ.Prime]
local notation "F" => ZMod q

def Pattern (p q : ℕ) {ℓ : ℕ} (u : ZMod ℓ) : Prop :=
  p%16=11 ∧ -(p:ZMod ℓ)=u ∧
    ∀ i : ℕ, i.Prime → i<q → i≠2 → i≠ℓ → -(p:ZMod i)=1

omit hq hl in
theorem ordinary {u : ZMod ℓ} (s : Pattern p q u) (i : ℕ)
    (prime : i.Prime) (lt : i<q) (ne : i≠ℓ) :
    legendreSym p i=if i=2 then -1 else 1 := by
  have mod := s.1
  split
  next h =>
    subst i
    rw [Nat.cast_ofNat,legendreSym.at_two (show p≠2 by omega),ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (show p%2≠0 by omega),ite_eq_right (by omega)]
  next h =>
    let _ : Fact i.Prime := ⟨prime⟩
    rw [VariableOrbitPrimeSigns.flip (by omega) h,legendreSym,Int.cast_neg,Int.cast_natCast,
      s.2.2 i prime lt h ne,map_one]

omit hq in
theorem special {u : ZMod ℓ} (s : Pattern p q u) (large : 3<ℓ) :
    legendreSym p ℓ=quadraticChar (ZMod ℓ) u := by
  have mod := s.1
  rw [VariableOrbitPrimeSigns.flip (by omega) (by omega),legendreSym,
    Int.cast_neg,Int.cast_natCast,s.2.1]

omit hq hl in
theorem agree {u v : ZMod ℓ} (a : Pattern p q u) (b : Pattern p' q v)
    (i : ℕ) (lt : i<q) (avoid : ¬ℓ∣i) : legendreSym p i=legendreSym p' i := by
  induction i using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime i hi =>
    have ne : i≠ℓ := fun e => avoid (e ▸ dvd_refl i)
    rw [ordinary a i hi lt ne,ordinary b i hi lt ne]
  | mul i j h g =>
    have pos : 0 < i*j := Nat.pos_of_ne_zero (by intro e; exact avoid (e.symm ▸ dvd_zero ℓ))
    have ip := Nat.pos_of_mul_pos_right pos
    have jp := Nat.pos_of_mul_pos_left pos
    rw [Nat.cast_mul,legendreSym.mul,legendreSym.mul,
      h (lt_of_le_of_lt (Nat.le_mul_of_pos_right i jp) lt) (fun d => avoid (dvd_mul_of_dvd_left d j)),
      g (lt_of_le_of_lt (Nat.le_mul_of_pos_left j ip) lt) (fun d => avoid (dvd_mul_of_dvd_right d i))]

theorem difference {v : ZMod ℓ} (a : Pattern p q (1:ZMod ℓ)) (b : Pattern p' q v)
    (large : 3<ℓ) (lo : ℓ<q) (hi : q<2*ℓ) (ns : quadraticChar (ZMod ℓ) v= -1) :
    moment p q - moment p' q = 2*(ℓ:F)^2 := by
  rw [moment,moment,←sum_sub_distrib,sum_eq_single_of_mem ℓ (mem_range.mpr lo)]
  · rw [special a large,special b large,ns,map_one,Int.cast_one,Int.cast_neg,Int.cast_one]
    ring
  intro i mem ne
  have lt := mem_range.mp mem
  by_cases z : i=0
  · subst i;simp
  have avoid : ¬ℓ∣i := by
    rintro ⟨k,h⟩
    have small : k<2 := by
      by_contra! c
      have := Nat.mul_le_mul_left ℓ c
      omega
    interval_cases k <;> simp_all
  rw [agree a b i lt avoid,sub_self]

theorem choose (large : 3<ℓ) (lo : ℓ<q) (hi : q<2*ℓ) :
    ∃ u : ZMod ℓ, Avoid u ∧ ∀ p : ℕ, ∀ [Fact p.Prime], Pattern p q u → moment p q ≠ 0 := by
  by_cases h : ∀ p : ℕ, ∀ [Fact p.Prime], Pattern p q (1:ZMod ℓ) → moment p q ≠ 0
  · exact ⟨1,VariableOrbitChainSign.one large,h⟩
  push Not at h
  obtain ⟨p,hp,a,z⟩ := h
  obtain ⟨v,hv,ns⟩ := VariableOrbitChainSign.choose large
  refine ⟨v,hv,?_⟩
  intro p' _ b z'
  have e := difference a b large lo hi ns
  rw [z,z',sub_zero] at e
  have t : (2:F)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have l : (ℓ:F)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hl.out.pos lo
  exact mul_ne_zero t (pow_ne_zero 2 l) e.symm

#print axioms ordinary
#print axioms special
#print axioms agree
#print axioms difference
#print axioms choose

end
end Proofs.Beal.VariableOrbitChainMoment
