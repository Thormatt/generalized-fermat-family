module

public import Proofs.Beal.VariableOrbitGaussDigits
public import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic

/-! # The Jacobi recursion without unit or carry tests

Frobenius strips trailing zeros. Otherwise subtracting one lowers the digit
sum by one. The Jacobi product gives the required divisibility at each step
without computing the residue of the Jacobi sum.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussCarries
open VariableOrbitGaussFractions (append)
noncomputable section
set_option maxHeartbeats 800000

variable {q n B : ℕ} [hq : Fact q.Prime]

theorem previous (h : n%q ≠ 0) :
    (Nat.digits q n).sum=(Nat.digits q (n-1)).sum+1 := by
  have r := Nat.mod_lt n hq.out.pos
  have e := Nat.mod_add_div n q
  have ea := append (n/q) r
  rw [e] at ea
  have eb := append (n/q) (by omega : n%q-1<q)
  rw [show n%q-1+q*(n/q)=n-1 by omega] at eb
  omega

variable {M R : Type*} [Field M] [Fintype M] [CommRing R] [IsDomain R]
    (χ : MulChar M R) (ψ : AddChar M R)

theorem reduce (ne : ∀ a : ℕ, 0<a → a<B → χ^a≠1)
    (stable : ∀ a : ℕ, gaussSum (χ^(q*a)) ψ = gaussSum (χ^a) ψ)
    (hn : 0<n) (bound : n<B) :
    gaussSum (χ^n) ψ ∣ gaussSum χ ψ ^ (Nat.digits q n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases en : n%q=0
    · have e : q*(n/q)=n := by simpa [en] using Nat.mod_add_div n q
      have s : n/q<n := Nat.div_lt_self hn hq.out.one_lt
      have p : 0<n/q := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at e; omega)
      have f := stable (n/q)
      rw [e] at f
      rw [f,Nat.digits_eq_cons_digits_div hq.out.one_lt hn.ne',List.sum_cons,en,zero_add]
      exact ih _ s p (s.trans bound)
    rw [previous en,pow_succ]
    by_cases one : n=1
    · simp [one]
    have prev := ih (n-1) (by omega) (by omega) (by omega)
    have product : χ^(n-1)*χ = χ^n := by rw [←pow_succ,Nat.sub_add_cancel hn]
    have h := jacobiSum_mul_nontrivial (show χ^(n-1)*χ≠1 by rw [product];exact ne n hn bound) ψ
    rw [product] at h
    exact (show gaussSum (χ^n) ψ ∣ gaussSum (χ^(n-1)) ψ * gaussSum χ ψ from
      ⟨_,h.symm⟩).trans (mul_dvd_mul_right prev _)

#print axioms reduce
end
end Proofs.Beal.VariableOrbitGaussCarries
