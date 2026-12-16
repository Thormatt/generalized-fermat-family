module

public import Solution

/-! Statement check, run by `repro/reproduce.sh`.

`bealConjecture` below is copied from Google DeepMind's formal-conjectures
(`FormalConjectures/Wikipedia/BealConjecture.lean`, namespace `BealConjecture`). The theorem
`beal_conjecture.variants.family` keeps its statement word for word, with the exponents still
variables, and adds only the hypotheses x = p, y = p, z = q for a pair (p, q) in
`GeneralizedFermatFamily.pairs`. It is closed by the project theorem. The axioms of each
declaration are printed below, including those of the two class-field laws. -/

public section

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

/-- The Beal conjecture for the exponents (p, p, q), for each of the 243 pairs. -/
theorem beal_conjecture.variants.family : ∀ pq ∈ GeneralizedFermatFamily.pairs, ∀ {A B C x y z : ℕ},
    x = pq.1 → y = pq.1 → z = pq.2 →
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id := by
  intro pq hpq A B C x y z hx hy hz hA hB hC _ _ _ h
  subst hx hy hz
  exact GeneralizedFermatFamily.beal pq hpq A B C hA hB hC h

end BealConjecture

#print axioms GeneralizedFermatFamily.no_primitive_solution
#print axioms GeneralizedFermatFamily.beal
#print axioms GeneralizedFermatFamily.q_dvd_abc
#print axioms GeneralizedFermatFamily.laws
#print axioms guestPrincipal
#print axioms guestDetect
#print axioms BealConjecture.beal_conjecture.variants.family
