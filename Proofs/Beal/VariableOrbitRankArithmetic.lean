module

public import Proofs.Beal.VariableOrbitRankCriterion
public import Proofs.Beal.VariableOrbitBernoulliBase
public import Proofs.Beal.VariableOrbitBernoulliReal
public import Proofs.Beal.VariableOrbitUniversalBase
public import Proofs.Beal.VariableOrbitUniversalReal
public import Proofs.Beal.VariableAwaySlope
import Mathlib.Tactic

/-! # Arithmetic inputs at odd half order and two distinguished Bernoulli rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankArithmetic
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField
open VariableOrbitRankAudit (count)
open VariableOrbitRankCriterion (numerator)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitProgressionConvolution (M)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)

local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

structure Preliminary (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  h : VariableAwayFields.Range p q
  big : 32<p
  large : 7≤q
  degree : Odd (orderOf (q:ZMod p))
  size : 2*orderOf (q:ZMod p)=p-1
  cop : (p:ZMod q)≠1
  slope : p<q → VariableAwaySlope.Sound p q
  base : ∃ l, Certificate q (-1:(ZMod p)ˣ) l

structure Tests (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop extends Preliminary p q where
  real : row p q (q-1) ∣ P p q
  rank : count (CyclotomicField (p*q) ℚ) toPreliminary.h ≤ q

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "E" => CyclotomicField (p*q) ℚ

theorem base_iff (ne : p≠q) (odd : Odd q) :
    (∃ l, Certificate q (-1:(ZMod p)ˣ) l) ↔ row p q 1 ∣ M p q :=
  (VariableOrbitUniversalBase.criterion odd).trans (VariableOrbitBernoulliBase.criterion ne odd)

theorem Preliminary.odd (a : Preliminary p q) : Odd q :=
  hq.out.odd_of_ne_two (by have := a.large; omega)

theorem Preliminary.real_iff (a : Preliminary p q) :
    (∃ (d : DigitData p q) (L : ZMod p → ZMod q) (b : ZMod q), Dual (vector d) L b) ↔
      row p q (q-1) ∣ P p q := by
  rw [VariableOrbitUniversalReal.criterion a.h.ne.symm a.h.odd a.cop a.odd,
    VariableOrbitBernoulliReal.real a.h.ne.symm]

theorem Preliminary.tests_iff (a : Preliminary p q) :
    Tests p q ↔ row p q (q-1) ∣ P p q ∧ count E a.h ≤ q :=
  ⟨fun t => ⟨t.real,t.rank⟩,fun t => ⟨a,t.1,t.2⟩⟩

theorem Tests.of_numerator (a : Preliminary p q) (real : row p q (q-1) ∣ P p q)
    (num : ¬ q^2 ∣ numerator E a.h) : Tests p q := by
  let _ : Fact (Odd q) := ⟨a.odd⟩
  exact ⟨a,real,VariableOrbitRankCriterion.bound E a.h num⟩

#print axioms base_iff
#print axioms Preliminary.odd
#print axioms Preliminary.real_iff
#print axioms Preliminary.tests_iff
#print axioms Tests.of_numerator

end
end Proofs.Beal.VariableOrbitRankArithmetic
