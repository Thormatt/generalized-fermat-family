module

public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! # One prime has no other multiple below the right exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionBertrand
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem pick {q : ℕ} [hq : Fact q.Prime] (large : 5≤q) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ<q ∧ q<2*ℓ := by
  obtain ⟨ℓ,hlt,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  obtain ⟨k,h⟩ := hq.out.odd_of_ne_two (by omega)
  exact ⟨ℓ,hlt,by omega,by omega⟩

#print axioms pick

end
end Proofs.Beal.VariableOrbitProgressionBertrand
