module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Nat.ModEq

public section

/-!
# A family of 243 cases of the generalized Fermat equation, and q ∣ abc for infinitely many p

This is the file a reader should audit. It uses only Mathlib.

* `pairs` is an explicit list of 243 pairs of distinct odd primes (p, q).
* `no_primitive_solution`: for every (p, q) in the list, a^p + b^p = c^q has no solution in
  integers with abc ≠ 0 and gcd(a, b, c) = 1.
* `beal`: for every (p, q) in the list, the Beal conjecture as stated in Google DeepMind's
  formal-conjectures holds at exponents (p, p, q).
* `q_dvd_abc`: for every prime q > 3 with 2^(q-1) ≢ 1 (mod q^2), there are infinitely many primes
  p > q such that every primitive integer solution of a^p + b^p = c^q has q ∣ abc. This is a
  divisibility statement, not an exclusion.
-/

namespace GeneralizedFermatFamily

/-- The 243 prime pairs (p, q). -/
def pairs : List (ℕ × ℕ) := [
  (17, 103), (17, 137), (19, 7), (19, 17), (19, 23), (19, 47), (19, 61), (19, 83), (19, 101), (23,
  13), (23, 29), (23, 31), (23, 47), (23, 59), (23, 73), (23, 101), (23, 127), (23, 131), (23,
  139), (23, 151), (23, 167), (23, 179), (23, 197), (29, 23), (29, 53), (29, 83), (29, 103), (29,
  107), (29, 139), (29, 199), (31, 7), (31, 47), (31, 59), (31, 109), (31, 113), (31, 157), (31,
  173), (37, 47), (37, 71), (37, 107), (37, 149), (41, 37), (41, 59), (41, 139), (43, 11), (43,
  17), (43, 23), (43, 41), (43, 47), (43, 101), (47, 7), (47, 17), (47, 37), (47, 53), (47, 61),
  (47, 83), (47, 89), (47, 97), (47, 101), (47, 103), (47, 131), (47, 149), (47, 173), (47, 191),
  (53, 47), (53, 89), (53, 107), (59, 7), (59, 17), (59, 41), (59, 71), (59, 79), (59, 107), (59,
  137), (59, 181), (59, 193), (61, 47), (61, 83), (61, 103), (61, 137), (61, 179), (61, 199), (67,
  17), (67, 29), (67, 71), (67, 103), (67, 131), (67, 167), (71, 37), (71, 73), (71, 79), (71,
  83), (71, 151), (71, 157), (71, 167), (71, 179), (71, 199), (79, 11), (79, 73), (79, 83), (79,
  89), (79, 101), (79, 179), (83, 7), (83, 11), (83, 17), (83, 23), (83, 29), (83, 61), (83, 131),
  (83, 191), (83, 199), (89, 67), (89, 167), (97, 61), (101, 19), (101, 71), (101, 79), (101,
  179), (101, 193), (103, 23), (103, 29), (103, 41), (103, 59), (103, 61), (103, 83), (103, 131),
  (103, 149), (103, 167), (107, 11), (107, 13), (107, 19), (107, 37), (107, 41), (107, 47), (107,
  61), (107, 79), (107, 83), (107, 101), (107, 149), (107, 151), (107, 163), (107, 199), (109, 7),
  (109, 131), (113, 109), (127, 17), (127, 41), (127, 47), (127, 149), (127, 179), (127, 191),
  (131, 43), (131, 59), (131, 89), (131, 107), (131, 109), (131, 113), (131, 179), (131, 191),
  (137, 59), (137, 197), (139, 7), (139, 41), (139, 71), (139, 89), (139, 107), (139, 131), (139,
  137), (139, 163), (139, 167), (139, 173), (139, 181), (139, 191), (139, 193), (149, 19), (149,
  31), (149, 67), (149, 107), (149, 127), (151, 17), (151, 43), (151, 47), (151, 59), (151, 103),
  (151, 137), (151, 173), (157, 17), (157, 47), (157, 67), (157, 71), (157, 113), (163, 43), (163,
  53), (163, 71), (163, 113), (163, 151), (163, 167), (163, 197), (167, 7), (167, 19), (167, 29),
  (167, 31), (167, 61), (167, 89), (167, 107), (167, 137), (167, 157), (167, 173), (167, 181),
  (167, 199), (173, 23), (173, 47), (173, 83), (173, 139), (173, 179), (179, 13), (179, 29), (179,
  43), (179, 47), (179, 61), (179, 67), (179, 139), (179, 149), (179, 151), (179, 191), (179,
  193), (179, 199), (181, 43), (181, 59), (191, 23), (191, 79), (191, 193), (191, 199), (197, 23),
  (197, 37), (197, 59), (197, 191), (199, 29), (199, 47), (199, 151), (199, 193), (7, 113)]

/-- **No primitive solutions** of a^p + b^p = c^q for each (p, q) in `pairs`. -/
theorem no_primitive_solution : ∀ pq ∈ pairs, ∀ a b c : ℤ, a * b * c ≠ 0 →
    Int.gcd (Int.gcd a b) c = 1 → a ^ pq.1 + b ^ pq.1 ≠ c ^ pq.2 := by
  sorry

/-- **Beal at exponents (p, p, q)** for each (p, q) in `pairs`. -/
theorem beal : ∀ pq ∈ pairs, ∀ A B C : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    A ^ pq.1 + B ^ pq.1 = C ^ pq.2 → 1 < Finset.gcd {A, B, C} id := by
  sorry

/-- **q ∣ abc for infinitely many p.** -/
theorem q_dvd_abc : ∀ q : ℕ, q.Prime → 3 < q → (2 : ZMod (q ^ 2)) ^ (q - 1) ≠ 1 →
    Set.Infinite {p : ℕ | p.Prime ∧ q < p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c = 1 → a ^ p + b ^ p = c ^ q → (q : ℤ) ∣ a * b * c} := by
  sorry

end GeneralizedFermatFamily
