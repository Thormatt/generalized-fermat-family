module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! # Exactly one orientation has odd order for two primes congruent to three mod four -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneOrient

theorem square {p : ℕ} [Fact p.Prime] (hp : p%4=3) {x : ZMod p} (nz : x≠0) :
    Odd (orderOf x) ↔ IsSquare x := by
  rw [ZMod.euler_criterion p nz]
  have half : Odd (p/2) := ⟨p/4,by omega⟩
  constructor
  · intro odd
    have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [show p-1=2*(p/2) by omega] at d
    exact orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.coprime_two_left.mpr odd).symm.dvd_of_dvd_mul_left d)
  · intro root
    exact half.of_dvd_nat (orderOf_dvd_of_pow_eq_one root)

theorem proper {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (hp : p%4=3) (hq : q%4=3) :
    Odd (orderOf (q : ZMod p)) ↔ ¬ Odd (orderOf (p : ZMod q)) := by
  rw [square hp (ZMod.prime_ne_zero p q ne),square hq (ZMod.prime_ne_zero q p ne.symm)]
  exact ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp hq ne

#print axioms square
#print axioms proper

end Proofs.Beal.VariableOrbitPlaneOrient
