module

public import Proofs.Beal.VariableOrbitProgressionBranches
public import Proofs.Beal.VariableOrbitProgressionCriterion
import Mathlib.Tactic

/-! # Polynomial criterion with exactly the exceptional local sieves -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionSieved
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitProgressionBranches (Necessary)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitProgressionCriterion (Pass)
open VariableOrbitJacobiInterior (Laws)
open VariableOrbitJacobiAxisFold (score)
open VariableMultiples (Excluded)
open VariableDiagonalSieve (DiagonalSieve)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
local notation "F" => (2:ZMod (q^2))^(q-1)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

structure LocalData (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  large : 5≤q
  lt : q<p
  red : (p:ZMod q)= -1
  degree : Odd (orderOf (q:ZMod p))
  size : q≤orderOf (q:ZMod p)
  axis : ∃ y : ZMod p, score q (orderOf (q:ZMod p)) y≠0

def Diagonal (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  (2:ZMod (q^2))^(q-1)=1 →
    DiagonalSieve (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) q

theorem tests (a : LocalData p q) (s : Necessary hv q) (ok : Pass p q) :
    VariableOrbitCompositeFamily.Tests p q := by
  have big := a.large
  have lt := a.lt
  have h : VariableAwayFields.Range p q := ⟨lt.ne,by omega⟩
  have odd := hq.out.odd_of_ne_two (by omega)
  have l := (VariableOrbitProgressionPolynomial.exact_test a.lt a.red odd).mp ok
  refine ⟨⟨by omega,h,odd,fun e => (lt.not_ge e.le).elim,?_,l.digits,?_,
    l.table h.ne.symm⟩,l.weights,a.axis⟩
  · exact (VariableOrbitProgressionBranches.criterion hv (by omega) a.red).mpr s
  intro t w hw
  exact VariableOrbitRayShiftLarge.visible h t odd hw a.degree a.size

theorem integer (laws : Laws) (a : LocalData p q) (s : Necessary hv q)
    (ok : Pass p q) : Excluded p q :=
  VariableOrbitCompositeFamily.integer laws (tests a s ok)

/-- At a reciprocal lift away from the two ramified exceptions the one
extra implication has a false antecedent for non-Wieferich q. -/
theorem away (laws : Laws) (a : LocalData p q) (ax : (p:ZMod (q^2))≠ -1)
    (ram : (p:ZMod (q^2))≠ -(F^2)) (d : Diagonal p q) (ok : Pass p q) : Excluded p q :=
  integer laws a ⟨d,fun e => (ax e).elim,fun e => (ram e).elim⟩ ok

#print axioms tests
#print axioms integer
#print axioms away

end
end Proofs.Beal.VariableOrbitProgressionSieved
