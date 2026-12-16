module

public import Proofs.Beal.VariableOrbitCMDeterminant
public import Proofs.Beal.VariableOrbitRankFamily
import Mathlib.Tactic

/-! # Two polynomial rows and an integer determinant suffice for the index-two family -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitCMDeterminant (delta)
open VariableOrbitRankArithmetic (Preliminary Tests)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitProgressionConvolution (M)
open VariableMultiples (Excluded)
set_option maxHeartbeats 5800000
set_option maxRecDepth 9200
set_option synthInstance.maxHeartbeats 210000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

local notation "E" => CyclotomicField (p*q) ℚ
local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

/-- No class number, unit, or character-product obligation in the arithmetic input. -/
structure Check (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop extends Preliminary p q where
  real : row p q (q-1) ∣ P p q
  det : ¬ q^2 ∣ (delta toPreliminary.h).natAbs

theorem tests (c : Check p q) : Tests p q := by
  let _ : Fact (Odd q) := ⟨c.toPreliminary.odd⟩
  exact Tests.of_numerator c.toPreliminary c.real
    (fun h => c.det ((VariableOrbitCMDeterminant.criterion E c.h 2).mp h))

variable (laws : Laws)
include laws

theorem integer (c : Check p q) : Excluded p q := by
  intro a b d nz prim
  exact VariableOrbitRankFamily.integer laws (tests c) nz prim

theorem multiples (c : Check p q) {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableOrbitRankFamily.multiples laws (tests c) ha hd hc sig eq

theorem arithmetic (h : VariableAwayFields.Range p q) (big : 32<p) (large : 7≤q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (cop : (p:ZMod q)≠1) (slope : p<q → VariableAwaySlope.Sound p q)
    (base : row p q 1 ∣ M p q) (real : row p q (q-1) ∣ P p q)
    (det : ¬ q^2 ∣ (delta h).natAbs) : Excluded p q := by
  have odd := hq.out.odd_of_ne_two (by omega)
  intro a b c nz prim
  exact integer laws ⟨⟨h,big,large,degree,size,cop,slope,
    (VariableOrbitRankArithmetic.base_iff h.ne.symm odd).mpr base⟩,real,det⟩ nz prim

#print axioms tests
#print axioms integer
#print axioms multiples
#print axioms arithmetic

end
end Proofs.Beal.VariableOrbitCMFamily
