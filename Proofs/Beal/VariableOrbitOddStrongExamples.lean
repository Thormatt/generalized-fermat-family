module

public import Proofs.Beal.VariableOrbitOddStrongPrime
import Mathlib.Tactic

/-! # Uniform primitive prime divisors for two infinite sequences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongExamples
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddStrongPrime (Special Witness primitive)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b : ℤ}

omit hp hq in
theorem nonzero (odd : Odd p) (off : ¬Special q a b) : a^p+b^p ≠ 0 := by
  intro h
  have e : a=-b := odd.pow_injective (by change a^p=(-b)^p; rw [odd.neg_pow]; exact eq_neg_of_add_eq_zero_left h)
  exact off (.inr (.inr (.inr (by rw [e,neg_add_cancel]; exact dvd_zero _))))

theorem prime (lt : q<p) (hl : 2<q) (hi : q≤7)
    (cop : IsCoprime a b) (off : ¬Special q a b) : Witness p q (a^p+b^p) (a+b) :=
  primitive lt hl hi cop (nonzero (hp.out.odd_of_ne_two (by omega)) off) off

theorem both (lt : q<p) (hl : 2<q) (hi : q≤7) :
    Witness p q (2^p+1) 3 ∧ Witness p q (2^p-1) 1 := by
  have off : ¬Special q 2 1 ∧ ¬Special q 2 (-1) := by
    rcases VariableOrbitOddStrongTests.tag hl hi with rfl|rfl|rfl <;> norm_num [Special]
  have ho := hp.out.odd_of_ne_two (by omega)
  constructor
  · simpa using prime lt hl hi (by simp) off.1
  simpa [ho.neg_pow,sub_eq_add_neg] using prime lt hl hi (by simp) off.2

def Multiplicities (q : ℕ) (a b : ℤ) : Set ℕ :=
  {r | Nat.Prime r ∧ ∃ p : ℕ, p.Prime ∧ q<p ∧ r%p=1 ∧
    (r:ℤ)∣a^p+b^p ∧ ¬(r:ℤ)∣a+b ∧ ¬q∣multiplicity (r:ℤ) (a^p+b^p)}

theorem infinite (hl : 2<q) (hi : q≤7) (cop : IsCoprime a b) (off : ¬Special q a b) :
    (Multiplicities q a b).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr⟩ := Nat.exists_infinite_primes (max N q + 1)
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨r,h,e,d,u,v⟩ := prime (p:=p) (by omega) hl hi cop off
  have top : p ≤ r := by
    by_contra! small
    rw [Nat.mod_eq_of_lt small] at e
    exact h.ne_one e
  exact ⟨r,⟨h,p,pr,by omega,e,d,u,v⟩,by omega⟩

#print axioms prime
#print axioms both
#print axioms infinite

end
end Proofs.Beal.VariableOrbitOddStrongExamples
