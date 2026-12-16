module

public import Proofs.Beal.VariableOrbitTracePattern
public import Proofs.Beal.VariableOrbitHalfCRT
import Mathlib.Tactic

/-! # Prime origins with all large-prime signs prescribed simultaneously -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTraceCRT
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitPrimeCRT (simultaneous)
open VariableOrbitTracePattern (target Pattern band)
variable {q : ℕ} [qp : Fact q.Prime]

theorem prescribe (large : 7≤q) {u : Finset ℕ} (sub : u⊆band q)
    {r : ZMod (q^2)} (hr : IsUnit r) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ (p : ZMod (q^2))=r ∧ Pattern q p u := by
  have sel {i : ℕ} (a : i ∈ u) := VariableOrbitTracePattern.mem.mp (sub a)
  let S := (range (q+1)).filter Nat.Prime
  have pr (i) (hi : i ∈ S) : i.Prime := (mem_filter.mp hi).2
  have mem (i : ℕ) (hi : i.Prime) (le : i ≤ q) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hi⟩
  let e (i : ℕ) := if i=q then 2 else if i ∈ u then 1 else q
  let a (i : ℕ) := if i=q then r.val else if i ∈ u then (-target u i).val else i^e i-1
  have std (i : ℕ) (hi : i ∈ S) (neq : i≠q) (nel : i ∉ u) :
      (a i : ZMod (i^e i))= -1 := by
    have hp : 0 < i^e i := pow_pos (pr i hi).pos _
    simp only [a,ite_eq_right neq,ite_eq_right nel,Nat.cast_sub hp,
      ZMod.natCast_self,Nat.cast_one,zero_sub]
  have eq : e q=2 := by simp [e]
  have aq : a q=r.val := by simp [a]
  have units (i : ℕ) (hi : i ∈ S) : (a i).Coprime (i^e i) := by
    rw [←ZMod.isUnit_iff_coprime]
    by_cases iq : i=q
    · subst i
      rw [eq,aq,ZMod.natCast_zmod_val]
      exact hr
    by_cases il : i ∈ u
    · let _ : Fact i.Prime := ⟨pr i hi⟩
      rw [show e i=1 by simp [e,iq,il],show a i=(-target u i).val by simp [a,iq,il],
        pow_one,ZMod.natCast_zmod_val]
      exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (VariableOrbitTracePattern.nonzero large sub))
    rw [std i hi iq il]
    exact isUnit_one.neg
  obtain ⟨p,hn,hp,ap⟩ := simultaneous S pr e a units n
  have atPrime (i : ℕ) (hi : i ∈ S) :
      (p : ZMod (i^e i))=(a i : ZMod (i^e i)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ap i hi)

  have div (i : ℕ) (pr : i.Prime) (lt : i<q) (ne : i ∉ u) : i^q ∣ p+1 := by
    have m := mem i pr lt.le
    have w := (atPrime i m).trans (std i m lt.ne ne)
    rw [show e i=q by simp [e,lt.ne,ne]] at w
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,w,neg_add_cancel]
  have avoid {ℓ : ℕ} (h : ℓ ∈ u) : ¬ℓ∣q-1 := by
    obtain ⟨_,prime,hi⟩ := sel h
    rintro ⟨k,h⟩
    have l : k < 2 := by
      by_contra! a
      have := Nat.mul_le_mul_left ℓ a
      omega
    have qodd := qp.out.odd_of_ne_two (by omega)
    have lodd := prime.odd_of_ne_two (by omega)
    obtain ⟨x,hx⟩ := qodd
    obtain ⟨y,hy⟩ := lodd
    interval_cases k <;> omega
  refine ⟨p,hn,hp,?_,?_,?_,?_⟩
  · have w := atPrime q (mem q qp.out le_rfl)
    rw [eq,aq,ZMod.natCast_zmod_val] at w
    exact w
  · have d : 8 ∣ p+1 := (pow_dvd_pow 2 (show 3≤q by omega)).trans
      (div 2 Nat.prime_two (by omega) (fun h => by have := (sel h).2.2;omega))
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
      (div i pr (by omega) (fun e => avoid e a))
  intro i pr lt
  by_cases ne : i ∈ u
  · let _ : Fact i.Prime := ⟨pr⟩
    have w := atPrime i (mem i pr lt.le)
    rw [show e i=1 by simp [e,lt.ne,ne],show a i=(-target u i).val by simp [a,lt.ne,ne],
      pow_one,ZMod.natCast_zmod_val] at w
    exact neg_eq_iff_eq_neg.mpr w
  rw [target,ite_eq_right ne]
  have d : i ∣ p+1 := (dvd_pow_self i qp.out.ne_zero).trans (div i pr lt ne)
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] at d
  exact neg_eq_of_add_eq_zero_right d

#print axioms prescribe

end
end Proofs.Beal.VariableOrbitTraceCRT
