module

public import Proofs.Beal.VariableOrbitOddStrongOrder
import Mathlib.Tactic

/-! # Infinitely many Fermat exponents with multiplicity prime to q -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongInfinite
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddStrongPrime (Special Witness)
open VariableOrbitOddStrongExamples (prime)
open VariableOrbitOddStrongOrder (order)
open VariableOrbitOddStrongLift (lift)
variable {p q : ℕ} {a b : ℤ}

def Exact (p q r : ℕ) (a b : ℤ) : Prop :=
  p<r ∧ r%p=1 ∧ (∃ hr : r.Prime,
    let _ : Fact r.Prime := ⟨hr⟩
    orderOf (-(a:ZMod r)/(b:ZMod r)) = p) ∧
  (r:ℤ)∣a^p+b^p ∧ ¬(r:ℤ)∣a+b ∧
  multiplicity (r:ℤ) (a^(r-1)-b^(r-1)) = multiplicity (r:ℤ) (a^p+b^p) ∧
  ¬q∣multiplicity (r:ℤ) (a^(r-1)-b^(r-1))

def Many (q : ℕ) (a b : ℤ) : Prop :=
  Set.Infinite {r : ℕ | ∃ p : ℕ, p.Prime ∧ q<p ∧ Exact p q r a b}

theorem upgrade [hp : Fact p.Prime] (lp : 2<p) (cop : IsCoprime a b)
    (w : Witness p q (a^p+b^p) (a+b)) : ∃ r, Exact p q r a b := by
  obtain ⟨r,hr,e,d,u,v⟩ := w
  have top : p<r := by
    rcases lt_trichotomy r p with lt|eq|gt
    · rw [Nat.mod_eq_of_lt lt] at e
      exact (hr.ne_one e).elim
    · rw [eq,Nat.mod_self] at e
      exact (Nat.zero_ne_one e).elim
    exact gt
  let _ : Fact r.Prime := ⟨hr⟩
  have odd := hp.out.odd_of_ne_two lp.ne'
  have m := lift odd lp hr e cop d
  exact ⟨r,top,e,⟨hr,order odd cop d u⟩,d,u,m,by rw [m]; exact v⟩

theorem many_of_each (hl : 2<q) (cop : IsCoprime a b)
    (each : ∀ p : ℕ, p.Prime → q<p → Witness p q (a^p+b^p) (a+b)) :
    Many q a b := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p,lt,pr⟩ := Nat.exists_infinite_primes (max N q + 1)
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨r,ok⟩ := upgrade (by omega) cop (each p pr (by omega))
  exact ⟨r,⟨p,pr,by omega,ok⟩,lt_trans (by omega : N<p) ok.1⟩

theorem verify [hq : Fact q.Prime] (hl : 2<q) (hi : q≤7)
    (cop : IsCoprime a b) (off : ¬Special q a b) :
    Many q a b ∧ ∀ p : ℕ, p.Prime → q<p → ∃ r, Exact p q r a b := by
  have each (p : ℕ) (pr : p.Prime) (lt : q<p) : Witness p q (a^p+b^p) (a+b) := by
    let _ : Fact p.Prime := ⟨pr⟩
    exact prime lt hl hi cop off
  refine ⟨many_of_each hl cop each,?_⟩
  intro p pr lt
  let _ : Fact p.Prime := ⟨pr⟩
  exact upgrade (hl.trans lt) cop (each p pr lt)

#print axioms upgrade
#print axioms verify

end
end Proofs.Beal.VariableOrbitOddStrongInfinite
