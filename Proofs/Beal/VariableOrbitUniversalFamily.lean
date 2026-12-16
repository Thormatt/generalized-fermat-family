module

public import Proofs.Beal.VariableOrbitUniversalLocal
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # A single polynomial and the exceptional local conditions for either ordering -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitUniversalLocal (Sieve sieve)
open VariableOrbitUniversalTrace (Pass exact_test)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitJacobiInterior (Laws)
open VariableMultiples (Excluded)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

/-- Both orders of the primes are permitted. The three sieves need
proof only on their respective exceptional lines. -/
structure Criterion (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  large : 5≤p
  range : VariableAwayFields.Range p q
  odd : Odd q
  slope : p<q → VariableAwaySlope.Sound p q
  exceptional : Sieve (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) q
  gcd : Pass p q

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem criterion : Tests p q ↔ Criterion p q := by
  constructor
  · intro t
    have h := t.common.range
    have odd := t.common.odd
    have l : VariableOrbitProgressionFamily.Linear p q :=
      ⟨t.weights,t.common.digits,fun _ => t.common.table⟩
    exact ⟨t.common.large,h,odd,t.common.slope,
      (sieve _ h.ne.symm odd h.odd l).mp t.common.sieve,
      (exact_test h odd).mpr ⟨⟨l,t.common.visible⟩,t.axis⟩⟩
  rintro ⟨size,h,odd,slope,ex,test⟩
  obtain ⟨⟨l,v⟩,a⟩ := (exact_test h odd).mp test
  exact ⟨⟨size,h,odd,slope,(sieve _ h.ne.symm odd h.odd l).mpr ex,
    l.digits,v,l.table h.ne.symm⟩,l.weights,a⟩

theorem integer (laws : Laws) (t : Criterion p q) : Excluded p q :=
  VariableOrbitCompositeFamily.integer laws (criterion.mpr t)

theorem multiples (laws : Laws) (t : Criterion p q)
    {A W C x y z : ℕ} (sa : A≠0) (sb : W≠0) (sc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + W^y = C^z) : 1 < Finset.gcd {A,W,C} id :=
  VariableOrbitCompositeFamily.multiples laws (criterion.mpr t) sa sb sc sig eq

#print axioms criterion
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitUniversalFamily
