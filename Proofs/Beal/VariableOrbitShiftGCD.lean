module

public import Proofs.Beal.VariableOrbitShiftChecklist
public import Proofs.Beal.VariableOrbitUniversalJoin
public import Proofs.Beal.VariableOrbitBernoulliLinear
import Mathlib.Tactic

/-! # A single polynomial gcd for the nonsplit odd-order criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftGCD
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitShiftChecklist (Range Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
open VariableOrbitUniversalJoin (J modulus)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableOrbitBernoulliLinear (Degrees)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ

def Pass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ g : (ZMod p)ˣ, normalize (EuclideanDomain.gcd (J q g) (modulus p q))=1

theorem exact_test (h : Range p q) : Pass p q ↔ Tests p q := by
  constructor
  · rintro ⟨g,e⟩
    rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,
      VariableOrbitUniversalJoin.criterion h.away h.odd g] at e
    exact ⟨h,e.1.2,e.2⟩
  rintro ⟨_,linear,vis⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=U)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  refine ⟨g,?_⟩
  rw [normalize_eq_one,EuclideanDomain.gcd_isUnit_iff,
    VariableOrbitUniversalJoin.criterion h.away h.odd g]
  exact ⟨⟨hg,linear⟩,vis⟩

theorem rows (h : Range p q) : Pass p q ↔ Degrees p q ∧ Visible h.away h.odd := by
  rw [exact_test h,←VariableOrbitBernoulliLinear.criterion h.ne h.away.odd h.odd]
  exact ⟨fun ⟨_,l,v⟩ => ⟨l,v⟩,fun e => ⟨h,e⟩⟩

theorem integer (laws : Laws) (h : Range p q) (pass : Pass p q) : Excluded p q :=
  VariableOrbitShiftChecklist.integer laws ((exact_test h).mp pass)

#print axioms exact_test
#print axioms rows
#print axioms integer

end
end Proofs.Beal.VariableOrbitShiftGCD
