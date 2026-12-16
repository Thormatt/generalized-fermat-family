module

public import Proofs.Beal.VariableOrbitPrimeCRT
public import Proofs.Beal.VariableOrbitChainSign
public import Proofs.Beal.VariableOrbitProgressionChoice
import Mathlib.Tactic

/-! # Simultaneous residues for p, its half and its eighth -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitChainCRT
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitPrimeCRT (simultaneous)

variable {q ℓ : ℕ} [qp : Fact q.Prime] [lp : Fact ℓ.Prime]

/-- Prescribe the class modulo q², and the class of −p modulo ℓ. All
other odd primes below q see −p as 1, and p is 11 modulo 16. -/
theorem prescribe (lo : ℓ < q) (large : 2 < ℓ)
    {r : ZMod (q^2)} (hr : IsUnit r) {u : ZMod ℓ} (hu : u ≠ 0) (n : ℕ) :
    ∃ p : ℕ, n < p ∧ p.Prime ∧ p%16=11 ∧ (p : ZMod (q^2))=r ∧
      -(p : ZMod ℓ)=u ∧ ∀ i : ℕ, i.Prime → i < q → i≠2 → i≠ℓ → -(p : ZMod i)=1 := by
  let S := (range (q+1)).filter Nat.Prime
  have pr (i) (hi : i ∈ S) : i.Prime := (mem_filter.mp hi).2
  have mem (i : ℕ) (hi : i.Prime) (le : i ≤ q) : i ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),hi⟩
  let e (i : ℕ) := if i=2 then 4 else if i=q then 2 else 1
  let a (i : ℕ) := if i=q then r.val else if i=ℓ then (-u).val else if i=2 then 11 else i^e i-1
  have std (i : ℕ) (hi : i ∈ S) (neq : i≠q) (nel : i≠ℓ) (nt : i≠2) :
      (a i : ZMod (i^e i))= -1 := by
    have hp : 0 < i^e i := pow_pos (pr i hi).pos _
    simp only [a,ite_eq_right neq,ite_eq_right nel,ite_eq_right nt,Nat.cast_sub hp,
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
    by_cases two : i=2
    · subst i
      rw [show e 2=4 by simp [e],show a 2=11 by simp [a,show 2≠q by omega,show 2≠ℓ by omega],
        ZMod.isUnit_iff_coprime]
      decide
    rw [std i hi iq il two]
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
    have w := (atPrime i m).trans (std i m lt.ne nl ne)
    rw [show e i=1 by simp [e,ne,lt.ne],pow_one] at w
    exact neg_eq_iff_eq_neg.mpr w


#print axioms prescribe

end
end Proofs.Beal.VariableOrbitChainCRT
