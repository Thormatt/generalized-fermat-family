module

public import Proofs.Beal.VariableOrbitProgressionCompressed
public import Proofs.Beal.VariableOrbitSafeTrace
import Mathlib.Tactic

/-! # A criterion with small right-prime sums and one determinant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeFamily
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

open VariableOrbitSafeTrace (moment)
open VariableOrbitProgressionFamily (Automatic)
open VariableOrbitProgressionSieved (LocalData)
open VariableOrbitProgressionDeterminant (D)

variable {r : ℕ} [hr : Fact r.Prime] (safe : p=2*r+1) (ro : Odd r)
    (large : q<p) (big : 5≤q) (cls : (p:ZMod q)= -1)
include safe ro large big cls

theorem data : LocalData p q ↔ moment p q≠0 := by
  have odd := hq.out.odd_of_ne_two (by omega)
  have d := VariableOrbitSafeDegree.degree safe ro large cls odd
  have iff := VariableOrbitSafeTrace.criterion safe ro large
  constructor
  · intro a
    have h := a.axis
    rw [d] at h
    exact iff.mp h
  intro h
  refine ⟨big,large,cls,?_,?_,?_⟩
  · rwa [d]
  · rw [d]
    exact VariableOrbitSafeDegree.size safe ro cls odd
  rw [d]
  exact iff.mpr h

theorem automatic : Automatic p q ↔
    F≠1 ∧ (p:ZMod (q^2))≠ -1 ∧ (p:ZMod (q^2))≠ -(F^2) ∧ moment p q≠0 := by
  have e := VariableOrbitProgressionExceptions.criterion (by omega : 2<q) cls
  have d := data safe ro large big cls
  constructor
  · intro a
    obtain ⟨nw,ax,ram⟩ := e.mp a.scalars
    exact ⟨nw,ax,ram,d.mp ⟨big,large,cls,a.degree,a.size,a.axis⟩⟩
  rintro ⟨nw,ax,ram,vis⟩
  have a := d.mpr vis
  exact ⟨big,large,e.mpr ⟨nw,ax,ram⟩,a.degree,a.size,a.axis⟩

variable {g : ZMod q} (hg : IsPrimitiveRoot g (q-1)) (ord : orderOf (q:ZMod r)=r-1)
variable (odd : Odd q)
include hg ord

theorem exact_test : (Automatic p q ∧ Linear p q) ↔
    F≠1 ∧ (p:ZMod (q^2))≠ -1 ∧ (p:ZMod (q^2))≠ -(F^2) ∧ moment p q≠0 ∧
      ¬(q:ℤ) ∣ D p odd g := by
  rw [automatic safe ro large big cls,
    VariableOrbitProgressionDeterminant.criterion safe ro large cls odd hg ord]
  simp only [and_assoc]

variable (test : ¬(q:ℤ) ∣ D p odd g) (trace : moment p q≠0)
include test trace

theorem sieved (laws : Laws) (s : Necessary hv q) : Excluded p q :=
  VariableOrbitProgressionSieved.integer laws ((data safe ro large big cls).mpr trace) s
    ((VariableOrbitProgressionCompressed.criterion safe ro large cls odd hg ord).mpr test)

theorem integer (laws : Laws) (nw : F≠1) (ax : (p:ZMod (q^2))≠ -1)
    (ram : (p:ZMod (q^2))≠ -(F^2)) : Excluded p q :=
  VariableOrbitProgressionCompressed.integer safe ro large cls odd hg ord laws
    ((automatic safe ro large big cls).mpr ⟨nw,ax,ram,trace⟩) test

theorem multiples (laws : Laws) (nw : F≠1) (ax : (p:ZMod (q^2))≠ -1)
    (ram : (p:ZMod (q^2))≠ -(F^2)) {a b c x y z : ℕ} (sa : a≠0) (sb : b≠0) (sc : c≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : a^x + b^y = c^z) : 1 < Finset.gcd {a,b,c} id :=
  VariableOrbitProgressionFamily.multiples laws
    ((automatic safe ro large big cls).mpr ⟨nw,ax,ram,trace⟩)
    ((VariableOrbitProgressionDeterminant.criterion safe ro large cls odd hg ord).mpr test)
    sa sb sc sig eq

#print axioms data
#print axioms automatic
#print axioms exact_test
#print axioms sieved
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitSafeFamily
