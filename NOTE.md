# Prior work and checks

Notation: (p, p, q) means a^p + b^p = c^q. A negative search ("none found") is evidence, not proof, that no earlier result exists. No claim of priority is made beyond what this note states.

## The 243 exclusions

| Pairs | Strongest prior result found | Refereed? | What the Lean proof adds |
|---|---|---|---|
| (7, 7, 113) | Partial: no non-trivial primitive solutions with 2 ∤ ab or 7 ∣ a + b (Billerey–Chen–Dieulefait–Freitas, "BCDF II", Math. Comp. 94 (2025), arXiv:2308.07062, Thm 1.4(1)). Dahmen–Siksek (2014) treat (7, 7, q) only for q < 100 | yes | Removes the residual case 2 ∣ ab, 7 ∤ a + b |
| The other 242 pairs (p from 17 to 199) | None found | — | Settles cases with no earlier concrete result found |

**Results that do not give these cases.** Several theorems cover ranges that include our exponents but give no explicit bound below 200, so they settle none of the pairs:
- Billerey–Chen–Dieulefait–Freitas, Proc. AMS 145 (2017), arXiv:1605.02198: for regular q ≥ 5, no solutions with q ∣ ab and 2 ∤ ab once p exceeds an uncomputed constant C(q).
- Mocanu, Res. Number Theory 9 (2023), arXiv:2212.10627, and Mocanu–Freitas (December 2026 preprint): solutions with 2 ∣ c, for fixed p under class-number conditions, once q exceeds an ineffective bound.
- Kara–Mocanu–Özman, Indag. Math. 37 (2026), arXiv:2404.07319: conditional on the weak Frey–Mazur conjecture, with ineffective constants (their Remark 1.4).
- Jha–Sahoo, Ramanujan J. (2025), arXiv:2502.09892: asymptotic, with an ineffective threshold.

The fixed-signature literature (surveys by Bennett–Mihăilescu–Siksek 2016, Bennett–Chen–Dahmen–Yazdani 2015, Ratcliffe–Grechuk 2025, Chen–Koutsianas 2025) lists no solved or partially solved (p, p, q) with p ≥ 17 and q ≥ 7, as far as we found. Results for p ∈ {5, 11, 13} or q ∈ {2, 3, 5} (Darmon–Merel, Stoll, BCDF I, Best–Dahmen–Freitas, Chen–Koutsianas, Jaswal) do not involve any of the 243 pairs.

## Broad unrefereed claims

These claim results that would include all 243 pairs. The first has a machine-checked Lean proof; the others do not:
- OpenAI, a Lean formalization of the full Beal conjecture in the repository openai/math (commit d8a83e9, December 2026), with an unrefereed manuscript that OpenAI says uses a different argument. Andrew Sutherland independently checked the Lean proof (https://math.mit.edu/~drew/beal/, 15 December 2026): it builds, every module passes kernel replay, `lake comparator` with several independent kernels accepts it, and it uses only the standard axioms. If that holds, all three theorems here follow from it. For `q_dvd_abc` this is because a primitive solution with abc ≠ 0 would contradict Beal, and q divides abc = 0 trivially. We have not checked it ourselves.
- Mihăilescu, *The strong Fermat-Catalan equation*, arXiv:2509.18275 (2025), Theorem 1: no non-trivial primitive solutions of x^p + y^p = z^q for distinct odd primes p > 3 and q.
- Zhou, arXiv:2510.05448v1 (October 2025), via inter-universal Teichmüller theory. The current version (v2, December 2026) presents bounds and leaves further families to later work. We saw only parts of it.
- Several December 2026 preprints derive the Beal conjecture from an explicit abc inequality, which is unproved.

None of them is refereed. These proofs are independent of their arguments.

## The q ∣ abc theorem

`q_dvd_abc` says that for every prime q > 3 with 2^(q−1) ≢ 1 (mod q²), infinitely many primes p > q have q ∣ abc for every primitive integer solution of a^p + b^p = c^q.

The closest precedent we found is Mihăilescu's unrefereed preprint *A Cylcotomic Investigation of the Fermat - Catalan Equation* (arXiv:math/0702766, 2007), Theorem 4. For p > q > 3 with −1 ∈ ⟨p mod q⟩, it assumes in addition that q does not divide the relative class number h⁻(Q(ζ_pq)). Under that hypothesis it concludes either a Wieferich-type congruence for one of 2, p, 2^(p−1)p^p, or a case including q² ∣ ab and p ∤ c. The primes p used here satisfy p ≡ −1 (mod q), and the theorem here needs no class-number hypothesis. We found no result giving that class-number condition for infinitely many p. The same preprint's Theorem 2 gives a congruence restriction on solutions under the hypothesis q ∤ h⁻_p.

## Known limits of this survey

- The survey was done by an AI agent (Gemini) and spot-checked by a second agent (Claude), who read BCDF II Theorem 1.4 in full. Zhou v2, the Mocanu–Freitas preprint, several surveys and Mihăilescu's 2007 preprint were read only in part or through summaries.
- Forward-citation searches were run for the (7, 7, q) family and some small pairs, not for every one of the 242 other pairs.
- The OpenAI formalization appeared two days before this note. Its status may change.

Corrections are welcome.

## Checks performed

Done on the files of this release (macOS, Apple silicon, Lean 4.36.0), in a copy where the two class-field laws in `Bridge/` are replaced by `sorry` placeholders, so that the outside library is not compiled here:

| Check | Result |
|---|---|
| `lake build Challenge Solution` (the 1,902 proof modules, the two placeholders, Challenge and Solution) | PASS; the only `sorry` warnings are the two placeholders and the three Challenge statements |
| `lake comparator` (Lean kernel and nanoda) with `comparator.json` | Rejected with `Illegal axiom detected: 'sorryAx'`, as expected from the placeholders |
| `lake comparator` restricted to `q_dvd_abc`, which does not use the laws | PASS: both kernels accept, "Your solution is okay!" |

Palomar's reusable verification workflow (pipeline commit `371b102`, profile `palomar-standard-v1`, a GitHub-hosted Linux runner), run on commit `ac8045c` of this repository: **PASS** ([run 49900917282](https://github.com/Thormatt/generalized-fermat-family/actions/runs/49900917282), 2026-12-16). It built ClassFieldTheory at `dd6dad1`, the bridge modules (`guestPrincipal`, `guestDetect`, `NyllPrincipal.principal` and `NyllPrincipal.integral` each report only `propext`, `Classical.choice` and `Quot.sound`) and `Solution`, and `lake comparator` reported "Your solution is okay!" for all three theorems, with the definition of `pairs` checked. The proof files have not changed since that commit.

`repro/reproduce.sh` compiles the ClassFieldTheory library from source; we have run it only through the workflow above, not on our own machine.

Earlier, on the workbench, the same proof modules were checked as follows. The 242 pairs and the transfer to the two laws were kernel-checked in a networkless Linux virtual machine together with ClassFieldTheory at `dd6dad1`, and replayed module by module with `leanchecker` on macOS. (7, 7, 113) was checked the same way. The two laws were proved from the library in the same Linux environment, with only `propext`, `Classical.choice` and `Quot.sound`.
