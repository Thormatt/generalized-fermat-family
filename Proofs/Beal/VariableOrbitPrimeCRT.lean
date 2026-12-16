module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-! # Simultaneous unit residues at small prime powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPrimeCRT
open Finset

/-- Arbitrarily large primes in all of a finite collection of prescribed
unit classes, one modulus for each prime in the set. -/
theorem simultaneous (S : Finset ℕ) (pr : ∀ i ∈ S, i.Prime) (e a : ℕ → ℕ)
    (units : ∀ i ∈ S, (a i).Coprime (i^e i)) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ ∀ i ∈ S, p ≡ a i [MOD i^e i] := by
  let m (i : ℕ) := i^e i
  have pos : ∀ i ∈ S, m i ≠ 0 := fun i hi => pow_ne_zero _ (pr i hi).ne_zero
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a m S pos
    (fun i hi j hj ne => (((Nat.coprime_primes (pr i hi) (pr j hj)).mpr ne).pow_left
      (e i)).pow_right (e j))
  have cop : k.Coprime (∏ i ∈ S, m i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi => (hk i hi).gcd_eq.trans (units i hi)
  obtain ⟨p,hn,hp,eq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (prod_ne_zero_iff.mpr pos) cop
  exact ⟨p,hn,hp,fun i hi => (eq.of_dvd (dvd_prod_of_mem m hi)).trans (hk i hi)⟩

variable {q ℓ : ℕ} [qp : Fact q.Prime] [lp : Fact ℓ.Prime]

/-- Prescribe the class modulo q², and the class of −p modulo ℓ. All
other odd primes below q see −p as 1, and p is 7 modulo 8. -/
theorem prescribe (lo : ℓ < q) (large : 2 < ℓ)
    {r : ZMod (q^2)} (hr : IsUnit r) {u : ZMod ℓ} (hu : u ≠ 0) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ p%8=7 ∧ (p : ZMod (q^2))=r ∧
      -(p : ZMod ℓ)=u ∧ ∀ i : ℕ, i.Prime → i < q → i≠2 → i≠ℓ → -(p : ZMod i)=1 := by
  let S := (range (q+1)).filter Nat.Prime
  have pr (i) (hi : i ∈ S) : i.Prime := (mem_filter.mp hi).2
  have mem (i : ℕ) (hi : i.Prime) (le : i ≤ q) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hi⟩
  let e (i : ℕ) := if i=2 then 3 else if i=q then 2 else 1
  let a (i : ℕ) := if i=q then r.val else if i=ℓ then (-u).val else i^e i-1
  have std (i : ℕ) (hi : i ∈ S) (neq : i≠q) (nel : i≠ℓ) :
      (a i : ZMod (i^e i))= -1 := by
    have hp : 0 < i^e i := pow_pos (pr i hi).pos _
    simp only [a,ite_eq_right neq,ite_eq_right nel,Nat.cast_sub hp,
      ZMod.natCast_self,Nat.cast_one,zero_sub]
  have eq : e q=2 := by simp [e,show q≠2 by omega]
  have el : e ℓ=1 := by simp [e,lo.ne,large.ne']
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
  refine ⟨p,hn,hp,?_,?_,?_,?_⟩
  · have h := ap 2 (mem 2 Nat.prime_two (by omega))
    norm_num [a,e,show 2≠q by omega,show 2≠ℓ by omega,Nat.ModEq] at h
    exact h
  · have w := atPrime q (mem q qp.out le_rfl)
    rw [eq,aq,ZMod.natCast_zmod_val] at w
    exact w
  · have w := atPrime ℓ (mem ℓ lp.out lo.le)
    rw [el,al,pow_one,ZMod.natCast_zmod_val] at w
    exact neg_eq_iff_eq_neg.mpr w
  · intro i hi lt ne nl
    have m := mem i hi lt.le
    have w := (atPrime i m).trans (std i m lt.ne nl)
    rw [show e i=1 by simp [e,ne,lt.ne],pow_one] at w
    exact neg_eq_iff_eq_neg.mpr w

#print axioms simultaneous
#print axioms prescribe
end Proofs.Beal.VariableOrbitPrimeCRT
