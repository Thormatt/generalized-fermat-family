module

public import Proofs.Beal.VariableOrbitFilteredCriterion
import Mathlib.Tactic

/-! # Single-value exclusions incorporating the homogeneous slope tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFilteredReplay
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitFilteredCriterion (value tests)
open VariableOrbitJacobiInterior (Laws)

def Signed : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime], 5≤p → p≠q → Odd q →
    ∀ g : (ZMod p)ˣ, value q g ≠ 0 →
    ∀ {a b c : ℤ}, a*b*c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a^p + b^p ≠ c^q

def Placements : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime], 5≤p → p≠q → Odd q →
    ∀ g : (ZMod p)ˣ, value q g ≠ 0 →
    ∀ {A W C x y z : ℕ}, A≠0 → W≠0 → C≠0 →
      ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
        (p ∣ x ∧ q ∣ y ∧ p ∣ z)) →
      A^x + W^y = C^z → 1 < Finset.gcd {A,W,C} id

theorem verify (laws : Laws) : Signed ∧ Placements := by
  constructor
  · intro p q _ _ large ne odd g ok
    exact VariableOrbitCompositeFamily.integer laws (tests large ne odd ok)
  intro p q _ _ large ne odd g ok A W C x y z
  exact VariableOrbitCompositeFamily.multiples laws (tests large ne odd ok)

section
open Polynomial
open VariableAwaySlope (Normalized)
open VariableOrbitSlopeChebyshev (U)
open VariableOrbitSlopeFilter (combined)
open VariableOrbitUniversalJoin (modulus)
open VariableOrbitUniversalTrace (test)
open VariableOrbitUniversalRegular (factor)
open VariableOrbitCompositeFamily (Tests)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- The test without an order comparison between the two primes. -/
def uniform (q : ℕ) [Fact q.Prime] (g : (ZMod p)ˣ) : ZMod q :=
  resultant (U ((q-1)/2)) (combined p q) * factor p q * resultant (modulus p q) (test q g)

theorem below (odd : Odd q) (lt : q<p) : Normalized p q := by
  intro t hd _
  have h : 2<q := by
    have := hq.out.odd_iff.mp odd
    have := hq.out.two_le
    omega
  have hu : (q:ZMod (q^2))*1 ≠ 0 := by
    rw [mul_one,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.out.pos (by nlinarith)
  rcases (VariableWrap.slope h lt (Or.inl hu) hd).resolve_left one_ne_zero with a|a|a
  · exact .inl a
  · exact .inr (.inl a.symm)
  · exact .inr (.inr a)

theorem unguarded (ne : p≠q) (odd : Odd q) : (p<q → Normalized p q) ↔ Normalized p q :=
  ⟨fun h => (lt_or_gt_of_ne ne).elim h (below odd),fun h _ => h⟩

variable (large : 5≤p) (ne : p≠q) (odd : Odd q)
include large ne odd

theorem same (g : (ZMod p)ˣ) : uniform q g≠0 ↔ value q g≠0 := by
  have mon : (U ((q-1)/2) : (ZMod q)[X]).Monic := by
    have eq : (q-1)/2=(q-1)/2-1+1 := by
      obtain ⟨k,hk⟩ := odd
      have := hq.out.two_le
      omega
    rw [eq]
    exact (VariableOrbitSlopeChebyshev.polynomial _).1
  have po := hp.out.odd_of_ne_two (by omega)
  have sl : resultant (U ((q-1)/2)) (combined p q)≠0 ↔ VariableOrbitFilteredScalar.scalar p q≠0 := by
    rw [VariableOrbitFilteredScalar.exact_test ne po odd,unguarded ne odd,←isUnit_iff_ne_zero,
      isUnit_resultant_iff_isCoprime mon,VariableOrbitSlopeNormalized.criterion ne.symm po odd]
  simp only [uniform,value,mul_ne_zero_iff,sl]

theorem criterion (g : (ZMod p)ˣ) :
    uniform q g≠0 ↔ orderOf g=p-1 ∧ factor p q≠0 ∧ Normalized p q ∧ Tests p q := by
  rw [same large ne odd,VariableOrbitFilteredCriterion.criterion large ne odd,unguarded ne odd]

end

#print axioms below
#print axioms unguarded
#print axioms same
#print axioms criterion
#print axioms verify

end
end Proofs.Beal.VariableOrbitFilteredReplay
