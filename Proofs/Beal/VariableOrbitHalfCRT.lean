module

public import Proofs.Beal.VariableOrbitPrimeCRT
public import Proofs.Beal.VariableOrbitChainSign
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # A single exceptional prime and divisibility by q minus one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitHalfCRT
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitPrimeCRT (simultaneous)
variable {q ℓ : ℕ} [qp : Fact q.Prime] [lp : Fact ℓ.Prime]

def Classes (q ℓ p : ℕ) (u : ZMod ℓ) : Prop :=
  p%8=7 ∧ q-1∣p+1 ∧ -(p:ZMod ℓ)=u ∧
    ∀ i : ℕ, i.Prime → i<q → i≠ℓ → -(p:ZMod i)=1

theorem prescribe (lo : ℓ < q) (hi : q<2*ℓ) (large : 3<ℓ)
    {r : ZMod (q^2)} (hr : IsUnit r) {u : ZMod ℓ} (hu : u ≠ 0) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ (p : ZMod (q^2))=r ∧ Classes q ℓ p u := by
  let S := (range (q+1)).filter Nat.Prime
  have pr (i) (hi : i ∈ S) : i.Prime := (mem_filter.mp hi).2
  have mem (i : ℕ) (hi : i.Prime) (le : i ≤ q) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hi⟩
  let e (i : ℕ) := if i=q then 2 else if i=ℓ then 1 else q
  let a (i : ℕ) := if i=q then r.val else if i=ℓ then (-u).val else i^e i-1
  have std (i : ℕ) (hi : i ∈ S) (neq : i≠q) (nel : i≠ℓ) :
      (a i : ZMod (i^e i))= -1 := by
    have hp : 0 < i^e i := pow_pos (pr i hi).pos _
    simp only [a,ite_eq_right neq,ite_eq_right nel,Nat.cast_sub hp,
      ZMod.natCast_self,Nat.cast_one,zero_sub]
  have eq : e q=2 := by simp [e]
  have el : e ℓ=1 := by simp [e,lo.ne]
  have aq : a q=r.val := by simp [a]
  have al : a ℓ=(-u).val := by simp [a,lo.ne]
  have units (i : ℕ) (hi : i ∈ S) : (a i).Coprime (i^e i) := by
    rw [←ZMod.isUnit_iff_coprime]
    by_cases iq : i=q
    · subst i
      rw [eq,aq,ZMod.natCast_zmod_val]
      exact hr
    by_cases il : i=ℓ
    · subst i
      rw [el,al,pow_one,ZMod.natCast_zmod_val]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hu)
    rw [std i hi iq il]
    exact isUnit_one.neg
  obtain ⟨p,hn,hp,ap⟩ := simultaneous S pr e a units n
  have atPrime (i : ℕ) (hi : i ∈ S) :
      (p : ZMod (i^e i))=(a i : ZMod (i^e i)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ap i hi)

  have div (i : ℕ) (pr : i.Prime) (lt : i<q) (ne : i≠ℓ) : i^q ∣ p+1 := by
    have m := mem i pr lt.le
    have w := (atPrime i m).trans (std i m lt.ne ne)
    rw [show e i=q by simp [e,lt.ne,ne]] at w
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,w,neg_add_cancel]
  have avoid : ¬ℓ∣q-1 := by
    rintro ⟨k,h⟩
    have l : k < 2 := by
      by_contra! a
      have := Nat.mul_le_mul_left ℓ a
      omega
    have qodd := qp.out.odd_of_ne_two (by omega)
    have lodd := lp.out.odd_of_ne_two (by omega)
    obtain ⟨x,hx⟩ := qodd
    obtain ⟨y,hy⟩ := lodd
    interval_cases k <;> omega
  refine ⟨p,hn,hp,?_,?_,?_,?_,?_⟩
  · have w := atPrime q (mem q qp.out le_rfl)
    rw [eq,aq,ZMod.natCast_zmod_val] at w
    exact w
  · have d : 8 ∣ p+1 := (pow_dvd_pow 2 (show 3≤q by omega)).trans
      (div 2 Nat.prime_two (by omega) (by omega))
    omega
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro i k pr dv
    by_cases zero : k=0
    · simp [zero]
    have a : i ∣ q-1 := (dvd_pow_self i zero).trans dv
    have lt := Nat.le_of_dvd (show 0<q-1 by omega) a
    have size := Nat.le_of_dvd (show 0<q-1 by omega) dv
    have h : k < i^k := Nat.lt_pow_self pr.one_lt
    exact (pow_dvd_pow i (show k≤q by omega)).trans
      (div i pr (by omega) (fun e => avoid (e ▸ a)))
  · have w := atPrime ℓ (mem ℓ lp.out lo.le)
    rw [el,al,pow_one,ZMod.natCast_zmod_val] at w
    exact neg_eq_iff_eq_neg.mpr w
  intro i pr lt ne
  have d : i ∣ p+1 := (dvd_pow_self i qp.out.ne_zero).trans (div i pr lt ne)
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] at d
  exact neg_eq_of_add_eq_zero_right d

#print axioms prescribe

end
end Proofs.Beal.VariableOrbitHalfCRT
