module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Proofs.Beal.VariableOrbitSweepTransfer
public import Proofs.Beal.VariableOrbitTwinSeven
public import Proofs.Beal.VariableMultiples
public import Proofs.Beal.VariableOrbitOddDeepControlsAudit
public import Bridge.GuestPrincipal
public import Bridge.GuestDetect

public section

/-!
# Proofs of the three Challenge theorems

The 242 certified pairs come from `VariableOrbitSweepTransfer.transfer`, and (7, 113) from
`VariableOrbitTwinSeven.integer`. Both take the two class-field laws `Laws`
(principal reciprocity and Artin detection). They are proved in `Bridge/` from Naganori
Yamaguchi's ClassFieldTheory library, pinned in `lakefile.toml`. The theorem `q_dvd_abc` needs
neither law.
-/

namespace GeneralizedFermatFamily

/-- The 243 prime pairs (p, q). This must stay identical to the definition in `Challenge`. -/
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

/-- The two class-field laws, proved from ClassFieldTheory. -/
theorem laws : Proofs.Beal.VariableOrbitRayAuxArtin.Laws := ⟨guestPrincipal, guestDetect⟩

theorem pairs_eq : pairs = Proofs.Beal.VariableOrbitSweepTransfer.rows ++ [(7, 113)] := by
  decide

set_option maxRecDepth 100000 in
theorem odd_left : ∀ pq ∈ pairs, Odd pq.1 := by
  decide

theorem excluded : ∀ pq ∈ pairs, Proofs.Beal.VariableMultiples.Excluded pq.1 pq.2 := by
  intro pq h
  rw [pairs_eq, List.mem_append] at h
  rcases h with h | h
  · exact (Proofs.Beal.VariableOrbitSweepTransfer.transfer laws).2.2.2.1 pq (List.mem_toFinset.mpr h)
  · simp only [List.mem_singleton] at h
    subst h
    exact Proofs.Beal.VariableOrbitTwinSeven.integer laws

/-- **No primitive solutions** of a^p + b^p = c^q for each (p, q) in `pairs`. -/
theorem no_primitive_solution : ∀ pq ∈ pairs, ∀ a b c : ℤ, a * b * c ≠ 0 →
    Int.gcd (Int.gcd a b) c = 1 → a ^ pq.1 + b ^ pq.1 ≠ c ^ pq.2 :=
  fun pq h _ _ _ nz prim => excluded pq h nz prim

/-- **Beal at exponents (p, p, q)** for each (p, q) in `pairs`. -/
theorem beal : ∀ pq ∈ pairs, ∀ A B C : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    A ^ pq.1 + B ^ pq.1 = C ^ pq.2 → 1 < Finset.gcd {A, B, C} id :=
  fun pq h _ _ _ ha hb hc eq => Proofs.Beal.VariableMultiples.multiples (excluded pq h)
    (odd_left pq h) ha hb hc (Or.inl ⟨dvd_refl _, dvd_refl _, dvd_refl _⟩) eq

/-- **q ∣ abc for infinitely many p.** -/
theorem q_dvd_abc : ∀ q : ℕ, q.Prime → 3 < q → (2 : ZMod (q ^ 2)) ^ (q - 1) ≠ 1 →
    Set.Infinite {p : ℕ | p.Prime ∧ q < p ∧
      ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c = 1 → a ^ p + b ^ p = c ^ q → (q : ℤ) ∣ a * b * c} :=
  Proofs.Beal.VariableOrbitOddDeepControlsAudit.audit.1

end GeneralizedFermatFamily
