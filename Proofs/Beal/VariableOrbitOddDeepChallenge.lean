module

public import Proofs.Beal.VariableOrbitOddDeepExplicit
import Mathlib.Tactic

/-! # Infinitely many left primes force divisibility at the right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepChallenge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepExplicit (line effect nonzero)

theorem progression :
    ∀ q : ℕ, q.Prime → 3<q → (2:ZMod (q^2))^(q-1)≠1 →
    let M := 2 * ∏ j ∈ (Finset.range q).erase 1, (1+(q-1)*j)
    ∃ u : ℕ, (u=1 ∨ u=(q-1)^2+1) ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ q*(q-1)*M*u-1 [MOD (q*(q-1))^2*M]} ∧
      ∀ p : ℕ, p.Prime → p ≡ q*(q-1)*M*u-1 [MOD (q*(q-1))^2*M] → q<p ∧
        ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → (q:ℤ)∣a*b*c := by
  intro q prime hl nw M
  let _ : Fact q.Prime := ⟨prime⟩
  have h := nonzero hl nw
  obtain ⟨u,choice,t⟩ := line hl h
  obtain ⟨many,each⟩ := effect hl h t.1
  exact ⟨u,choice,many,fun p pr ok => ⟨(each p pr ok).1,fun _ _ _ => (each p pr ok).2⟩⟩

theorem infinite :
    ∀ q : ℕ, q.Prime → 3<q → (2:ZMod (q^2))^(q-1)≠1 →
    Set.Infinite {p : ℕ | p.Prime ∧ q<p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → (q:ℤ)∣a*b*c} := by
  intro q prime hl nw
  obtain ⟨u,_,many,each⟩ := progression q prime hl nw
  apply many.mono
  rintro p ⟨pr,ok⟩
  exact ⟨pr,each p pr ok⟩

#print axioms infinite
#print axioms progression

end
end Proofs.Beal.VariableOrbitOddDeepChallenge
