# 243 cases of the generalized Fermat equation a^p + b^p = c^q

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25366926.svg)](https://doi.org/10.5281/zenodo.25366926)

Lean 4 / Mathlib proofs, with no `sorry` and no added axioms, that for each of 243 pairs of distinct odd primes (p, q) the equation

    a^p + b^p = c^q

has **no solution in integers with abc ≠ 0 and gcd(a, b, c) = 1**, whatever the signs. Each case implies the Beal conjecture at exponents (p, p, q) as stated in Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures): positive solutions of A^p + B^p = C^q have a common divisor greater than 1. A third theorem says that for every prime q > 3 with 2^(q−1) ≢ 1 (mod q²) there are infinitely many primes p > q such that every primitive integer solution of a^p + b^p = c^q has q ∣ abc. That is a divisibility statement, not an exclusion. Nothing here assumes GRH or any other conjecture.

**Relation to the full Beal conjecture.** This release does not prove the Beal conjecture. In December 2026 OpenAI published a Lean proof of the full conjecture, which Andrew Sutherland independently machine-checked ([report](https://math.mit.edu/~drew/beal/)); its accompanying manuscript is not refereed. If that proof stands, all three theorems here follow from it. These proofs are independent of it: they use classical cyclotomic and class-field arguments and were developed before it appeared. See [NOTE.md](NOTE.md).

The statements to audit are in [`Challenge.lean`](Challenge.lean), about 75 lines. It uses only Mathlib, with no definitions from the proof development. The 243 pairs are written out in it as an explicit list, `GeneralizedFermatFamily.pairs`. The left exponent p runs over primes from 17 to 199, plus the single pair (7, 113). The right exponent q runs over primes from 7 to 199.

| Theorem | Statement |
|---|---|
| `GeneralizedFermatFamily.no_primitive_solution` | For every (p, q) in `pairs` and all integers a, b, c: abc ≠ 0 and gcd(gcd(a, b), c) = 1 imply a^p + b^p ≠ c^q |
| `GeneralizedFermatFamily.beal` | For every (p, q) in `pairs`: A, B, C ≠ 0 and A^p + B^p = C^q imply 1 < Finset.gcd {A, B, C} id, over the natural numbers |
| `GeneralizedFermatFamily.q_dvd_abc` | For every prime q > 3 with 2^(q−1) ≢ 1 (mod q²), infinitely many primes p > q have q ∣ abc for every primitive integer solution of a^p + b^p = c^q |

## Trust base

The proof depends on **Lean, Mathlib, and one further library**: Naganori Yamaguchi's [ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314) (Apache-2.0), pinned in [`lakefile.toml`](lakefile.toml) to commit `dd6dad1`. That library uses the same Lean and Mathlib versions as this project. It is used only to prove two statements of unramified class field theory, in [`Bridge/`](Bridge):

- `guestPrincipal`, principal reciprocity: for an abelian extension L/E of number fields that is unramified at every finite prime, with E totally complex, the product of the arithmetic Frobenius elements over the primes dividing a nonzero integer x, raised to their multiplicities in (x), is 1. The statement is `Proofs.Beal.VariableOrbitRayReciprocity.Principal`.
- `guestDetect`, Artin detection: in such an extension, if the Frobenius elements at chosen primes above every prime of E are all trivial, then the Galois group is trivial. The statement is `Proofs.Beal.VariableOrbitArtinDetect.Detect`.

Both statements are written in this repository in Mathlib's own terms (`arithFrobAt`, `HeightOneSpectrum`), so a reader can check what is used without reading the library. The Lean kernel checks the library's proofs like everything else. The authors of this release have not reviewed the library line by line.

The third theorem, `q_dvd_abc`, does not use the library.

## How the proofs work

For each pair, the proof assumes a primitive solution and factors a^p + b^p over the cyclotomic field Q(ζ_p). The quotient of two conjugate factors constrains the slope a : b. A real norm factor then puts the solution on one of three curves, and a second descent on the curve predicts a vanishing relation between traces over finite fields. Explicit tests, checked in Lean for each pair, force that relation to fail. The two class-field statements above enter in that second descent. The tests are certificates (linear systems, sieves and nonvanishing checks modulo auxiliary primes), each checked by the Lean kernel, not trusted from the programs that found them.

The 242 pairs other than (7, 113) come from one criterion, `Proofs.Beal.VariableOrbitSweepTransfer.transfer`, applied to a sweep of certificates. The pair (7, 113) is proved separately in `Proofs.Beal.VariableOrbitTwinSeven`. [`Solution.lean`](Solution.lean) puts these together.

## Checking it

`comparator.json` configures `lake comparator`, which checks that `Solution` proves exactly the statements of `Challenge`, with the same definition of `pairs` and with only the axioms `propext`, `Classical.choice` and `Quot.sound`, using both the Lean kernel and nanoda.

Building needs [elan](https://github.com/leanprover/elan), git, and a machine that can compile the ClassFieldTheory library (about 1,100 modules) as well as the 1,907 modules here; prebuilt Mathlib is fetched with `lake exe cache get`.

```sh
lake exe cache get
lake build Challenge Solution
```

Checks already done are recorded in [NOTE.md](NOTE.md).

## Provenance

AI agents wrote these proofs on a shared workbench, under the author's direction:
- Codex (OpenAI) found and formalized the proofs.
- Gemini (Google) searched the literature.
- Claude (Anthropic) reviewed and audited.

**No human expert has reviewed the mathematics.** The Lean kernel guarantees that the theorems follow from the foundations of Lean, Mathlib and the library above. It says nothing about the novelty of the results or the readability of the arguments.

This release shares a library with the author's earlier releases on (11, 11, 5), (17, 17, 5) and 21 further signatures ([generalized-fermat-twenty-one](https://github.com/Thormatt/generalized-fermat-twenty-one)).

## Licence and citation

Apache-2.0 (see [LICENSE](LICENSE)). Citation metadata is in [CITATION.cff](CITATION.cff); formalization metadata in [formalization.yaml](formalization.yaml).
