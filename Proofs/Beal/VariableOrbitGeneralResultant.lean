module

public import Proofs.Beal.VariableOrbitSlopeExact
public import Proofs.Beal.VariableOrbitSlopeCriterion
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # One resultant for all normalized cross differences -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGeneralResultant
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitSlopeChebyshev (U polynomial)
open VariableOrbitSlopeCommon (common)
open VariableSlope (crossDifference)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def scalar (p q : ℕ) [Fact q.Prime] : ZMod q :=
  if p<q then resultant (U ((q-1)/2)) (common p q) else 1

omit hp in
theorem criterion (odd : Odd q) :
    scalar p q≠0 ↔ (p<q → IsCoprime (U ((q-1)/2)) (common p q)) := by
  have mon : (U ((q-1)/2) : (ZMod q)[X]).Monic := by
    have eq : (q-1)/2=(q-1)/2-1+1 := by
      obtain ⟨k,hk⟩ := odd;have := hq.out.two_le;omega
    rw [eq]
    exact (polynomial _).1
  by_cases lt : p<q
  · rw [scalar,ite_eq_left lt,←isUnit_iff_ne_zero,isUnit_resultant_iff_isCoprime mon]
    exact ⟨fun h _ => h,fun h => h lt⟩
  simp [scalar,lt]

theorem exact_test (ne : p≠q) (po : Odd p) (odd : Odd q) :
    scalar p q≠0 ↔ (p<q → ∀ t : ZMod (q^2),
      cyclotomic p _ ∣ crossDifference q 1 t → t=0 ∨ t=1 ∨ 1+t=0) := by
  rw [criterion odd,VariableOrbitSlopeExact.criterion ne.symm po odd]

theorem sound (ne : p≠q) (po : Odd p) (odd : Odd q) (ok : scalar p q≠0)
    (lt : p<q) : VariableAwaySlope.Sound p q :=
  VariableOrbitSlopeCriterion.sound ne.symm po odd ((criterion odd).mp ok lt)

#print axioms criterion
#print axioms exact_test
#print axioms sound

end
end Proofs.Beal.VariableOrbitGeneralResultant
