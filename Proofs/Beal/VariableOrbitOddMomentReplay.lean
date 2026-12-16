module

public import Proofs.Beal.VariableOrbitOddMomentInfinite
import Mathlib.Tactic

/-! # A moment criterion, its infinite slope example and conditional signed applications -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentReplay
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMomentGuide (Regular slope integer)
open VariableOrbitOddReady (Data Remaining Cross)
open VariableOrbitRayReciprocity (Principal)
open VariableMultiples (Excluded)

def Slopes : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], q<p → 2<q →
    (p:ZMod q) ≠ 1 → Regular p q → Cross p q

def Three : Prop :=
  ∀ p : ℕ, p.Prime → p%6 = 5 → Cross p 3

def Many : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ 3 < p ∧
    ∀ a b c : ℤ, Int.gcd (Int.gcd a b) c=1 → a^p+b^p=c^3 → c≠0 →
      VariableSlope.crossDifference 3 a b = 0}

def Signed : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], ∀ D : Data p q,
    Remaining D → (p:ZMod q) ≠ 1 → Regular p q → Excluded p q

def Placements : Prop :=
  ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], ∀ D : Data p q,
    Remaining D → (p:ZMod q) ≠ 1 → Regular p q →
    ∀ {A B C x y z : ℕ}, A≠0 → B≠0 → C≠0 →
      ((p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
        (p ∣ x ∧ q ∣ y ∧ p ∣ z)) →
      A^x + B^y = C^z → 1 < Finset.gcd {A,B,C} id

theorem verify (recip : Principal) : Slopes ∧ Three ∧ Many ∧ Signed ∧ Placements := by
  refine ⟨fun _ _ _ _ => slope,?_,VariableOrbitOddMomentInfinite.infinite,
    fun _ _ _ _ => integer recip,?_⟩
  · intro p prime
    let _ : Fact p.Prime := ⟨prime⟩
    exact VariableOrbitOddMomentThree.slope
  intro p q hp hq D h ne test A B C x y z a b c sig eq
  exact VariableMultiples.multiples (integer recip D h ne test) (hp.out.odd_of_ne_two
    D.range.odd.ne') a b c sig eq

#print axioms verify

end
end Proofs.Beal.VariableOrbitOddMomentReplay
