module

public import Proofs.Beal.VariableOrbitFilteredReplay
import Mathlib.Tactic

/-! # Keeping the exceptional lines for independent local sieves -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitFilteredSieve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableAwaySlope (Normalized)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitFilteredCriterion (bare value)
open VariableOrbitUniversalLocal (Sieve)
open VariableOrbitJacobiInterior (Laws)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

abbrev Exceptional (p q : ℕ) [Fact p.Prime] : Prop :=
  Sieve (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) q

section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
variable (large : 5≤p) (ne : p≠q) (odd : Odd q)
include large ne odd

theorem criterion (g : U) :
    bare q g≠0 ∧ Exceptional p q ↔ orderOf g=p-1 ∧ (p<q → Normalized p q) ∧ Tests p q := by
  have h : VariableAwayFields.Range p q := ⟨ne.symm,by omega⟩
  rw [VariableOrbitFilteredCriterion.bare_criterion large ne odd g,
    VariableOrbitUniversalFamily.criterion]
  constructor
  · rintro ⟨⟨gen,sl,ok⟩,ex⟩
    exact ⟨gen,sl,large,h,odd,fun lt => VariableAwaySlope.sound (sl lt) odd,ex,ok⟩
  rintro ⟨gen,sl,ok⟩
  exact ⟨⟨gen,sl,ok.gcd⟩,ok.exceptional⟩

theorem exact_test (g : U) :
    bare q g≠0 ∧ Exceptional p q ↔ orderOf g=p-1 ∧ Normalized p q ∧ Tests p q := by
  rw [criterion large ne odd g,VariableOrbitFilteredReplay.unguarded ne odd]

theorem tests {g : U} (ok : bare q g≠0) (ex : Exceptional p q) : Tests p q :=
  ((criterion large ne odd g).mp ⟨ok,ex⟩).2.2

theorem improves {g : U} (ok : VariableOrbitGeneralJoin.value q g≠0) : value q g≠0 := by
  obtain ⟨gen,sl,nz,t⟩ := (VariableOrbitGeneralJoin.criterion large ne odd g).mp ok
  have po := hp.out.odd_of_ne_two (by omega)
  exact (VariableOrbitFilteredCriterion.criterion large ne odd g).mpr
    ⟨gen,nz,(VariableOrbitFilteredScalar.exact_test ne po odd).mp
      (VariableOrbitFilteredScalar.improves odd sl),t⟩

theorem admits {g : U} (ok : value q g≠0) : bare q g≠0 ∧ Exceptional p q := by
  obtain ⟨gen,_,sl,t⟩ := (VariableOrbitFilteredCriterion.criterion large ne odd g).mp ok
  exact (criterion large ne odd g).mpr ⟨gen,sl,t⟩

end

def Signed : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime], 5≤p → p≠q → Odd q →
    ∀ g : (ZMod p)ˣ, bare q g ≠ 0 → Exceptional p q →
    ∀ {a b c : ℤ}, a*b*c ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → a^p + b^p ≠ c^q

def Placements : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime], 5≤p → p≠q → Odd q →
    ∀ g : (ZMod p)ˣ, bare q g ≠ 0 → Exceptional p q →
    ∀ {A W C x y z : ℕ}, A≠0 → W≠0 → C≠0 →
      ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
        (p ∣ x ∧ q ∣ y ∧ p ∣ z)) →
      A^x + W^y = C^z → 1 < Finset.gcd {A,W,C} id

theorem verify (laws : Laws) : Signed ∧ Placements := by
  constructor
  · intro p q _ _ large ne odd g ok ex
    exact VariableOrbitCompositeFamily.integer laws (tests large ne odd ok ex)
  intro p q _ _ large ne odd g ok ex A W C x y z
  exact VariableOrbitCompositeFamily.multiples laws (tests large ne odd ok ex)

#print axioms criterion
#print axioms exact_test
#print axioms tests
#print axioms improves
#print axioms admits
#print axioms verify

end
end Proofs.Beal.VariableOrbitFilteredSieve
