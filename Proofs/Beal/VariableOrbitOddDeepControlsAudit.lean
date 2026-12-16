module

public import Proofs.Beal.VariableOrbitOddDeepControls
public import Proofs.Beal.VariableOrbitOddDeepChallenge
import Mathlib.Tactic

/-! # One review target for the infinite divisibility theorem and its controls -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepControlsAudit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddDeepChallenge (progression infinite)
open VariableOrbitOddDeepControls (five wieferich)

local instance : Fact (Nat.Prime 1093) := ⟨wieferich.1⟩

theorem audit :
    (∀ q : ℕ, q.Prime → 3<q → (2:ZMod (q^2))^(q-1)≠1 →
    Set.Infinite {p : ℕ | p.Prime ∧ q<p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → (q:ℤ)∣a*b*c}) ∧
    (∀ q : ℕ, q.Prime → 3<q → (2:ZMod (q^2))^(q-1)≠1 →
    let M := 2 * ∏ j ∈ (Finset.range q).erase 1, (1+(q-1)*j)
    ∃ u : ℕ, (u=1 ∨ u=(q-1)^2+1) ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ q*(q-1)*M*u-1 [MOD (q*(q-1))^2*M]} ∧
      ∀ p : ℕ, p.Prime → p ≡ q*(q-1)*M*u-1 [MOD (q*(q-1))^2*M] → q<p ∧
        ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^q → (q:ℤ)∣a*b*c) ∧
    (Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 79559 [MOD 1591200]} ∧
      ∀ p : ℕ, p.Prime → p ≡ 79559 [MOD 1591200] → 5<p ∧
        ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^5 → (5:ℤ)∣a*b*c) ∧
    (Nat.Prime 1093 ∧ (2:ZMod (1093^2))^(1093-1)=1) ∧
    (¬∃ u, VariableOrbitOddDeepFamily.Line 1093 u) :=
  ⟨infinite,progression,five,⟨wieferich.1,wieferich.2.1⟩,wieferich.2.2⟩

#print axioms audit

end
end Proofs.Beal.VariableOrbitOddDeepControlsAudit
