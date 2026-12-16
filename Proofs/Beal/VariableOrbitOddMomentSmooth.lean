module

public import Proofs.Beal.VariableOrbitOddMomentPeriod
import Mathlib.Tactic

/-! # Two smooth-part decompositions for adaptive multipliers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentSmooth
open VariableOrbitOddMomentCarry (span)

structure Data (p q A H a : ℕ) (up add : Bool) : Prop where
  posA : 0<A
  posH : 0<H
  posa : 0<a
  base : if up then p=q*A+1 else p+1=q*A
  split : if add then p=H*a+1 else p+1=H*a
  dv : q-1∣H
  cop : (q-1).Coprime a
  prime : q.Coprime H
  aux : (q-2).Coprime H
  amod : A%(q-1) = (if up then (if add then 0 else q-3) else (if add then 2 else 0))
  pmod : p%span q = (if up then (if add then 1 else span q+1-2*q)
    else (if add then 2*q-1 else span q-1))

theorem strip {q : ℕ} (c : q.Coprime (q-1)) (d : (q-2).Coprime (q-1))
    {n : ℕ} (hn : 0<n) :
    ∃ H a : ℕ, 0<H ∧ 0<a ∧ n=H*a ∧ (q-1).Coprime a ∧
      q.Coprime H ∧ (q-2).Coprime H := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : (q-1).Coprime n
    · exact ⟨1,n,by decide,hn,(one_mul _).symm,h,Nat.coprime_one_right _,
        Nat.coprime_one_right _⟩
    let g := (q-1).gcd n
    have gp : 0<g := Nat.gcd_pos_of_pos_right _ hn
    have big : 1<g := by
      have small : g≠1 := fun e => h (Nat.coprime_iff_gcd_eq_one.mpr e)
      omega
    obtain ⟨b,eb⟩ : g∣n := Nat.gcd_dvd_right _ _
    have bp : 0<b := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at eb; omega)
    have sm : b<n := by rw [eb]; nlinarith
    obtain ⟨H,a,hH,ha,eq,co,pr,ax⟩ := ih b sm bp
    have dv : g∣q-1 := Nat.gcd_dvd_left _ _
    exact ⟨g*H,a,Nat.mul_pos gp hH,ha,by rw [eb,eq,mul_assoc],co,
      (Nat.Coprime.of_dvd_right dv c).mul_right pr,
      (Nat.Coprime.of_dvd_right dv d).mul_right ax⟩

theorem factor {p q : ℕ} (hp : 1<p) (qs : q=5 ∨ q=7) (add : Bool)
    (modulus : if add then p%(q-1)=1 else p%(q-1)=q-2) :
    ∃ H a : ℕ, 0<H ∧ 0<a ∧ (if add then p=H*a+1 else p+1=H*a) ∧
      q-1∣H ∧ (q-1).Coprime a ∧ q.Coprime H ∧ (q-2).Coprime H := by
  have c : q.Coprime (q-1) := by rcases qs with rfl|rfl <;> decide
  have d : (q-2).Coprime (q-1) := by rcases qs with rfl|rfl <;> decide
  let n := if add then p-1 else p+1
  have hn : 0<n := by unfold n; split <;> omega
  obtain ⟨H,a,hH,ha,eq,co,pr,ax⟩ := strip c d hn
  have dv : q-1∣n := by
    rcases qs with rfl|rfl <;> cases add <;> simp [n] at modulus ⊢ <;> omega
  exact ⟨H,a,hH,ha,by cases add <;> simp [n] at eq ⊢ <;> omega,
    co.dvd_of_dvd_mul_right (eq ▸ dv),co,pr,ax⟩

#print axioms strip
#print axioms factor

end Proofs.Beal.VariableOrbitOddMomentSmooth
