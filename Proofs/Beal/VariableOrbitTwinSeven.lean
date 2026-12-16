module

public import Proofs.Beal.VariableOrbitTwinFamily
public import Proofs.Beal.VariableOrbitTwinSevenSmall
public import Proofs.Beal.VariableOrbitTwinSevenRank
public import Proofs.Beal.VariableOrbitTwinSevenVisible
import Mathlib.Tactic

/-! # The split family at (7,7,113) under the two Artin laws -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSeven
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRayAuxArtin (Laws)
open VariableMultiples (Excluded)
open scoped VariableOrbitTwinSevenBase VariableOrbitTwinHist1583
open VariableOrbitTwinSevenPlaces (hw)
open VariableOrbitTwinSevenTable (table)
open VariableOrbitTwinSevenVisible (live)
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 10500

theorem h : VariableAwayFields.Range 7 113 := ⟨by decide,by decide⟩

theorem tests : VariableOrbitTwinFamily.Tests h hw := by
  obtain ⟨base,slope,axis,inf,eq0,eq1,real⟩ :=
    VariableOrbitTwinSevenSmall.tests h VariableOrbitTwinSevenBase.odd113.out
  exact ⟨by decide,⟨_,base⟩,real,slope,eq0,eq1,axis,inf⟩

theorem integer (laws : Laws) : Excluded 7 113 := by
  intro a b c nz prim
  exact VariableOrbitTwinFamily.criterion h hw laws tests (VariableOrbitTwinSevenRank.test h)
    (table h) (r:=47) ⟨24,rfl⟩ (by decide) (live h) nz prim

theorem integer_excluded (laws : Laws) {a b c : ℤ} (nz : a*b*c ≠ 0)
    (prim : Int.gcd (Int.gcd a b) c = 1) : a^7 + b^7 ≠ c^113 :=
  integer laws nz prim

theorem beal (laws : Laws) {A B C x y z : ℕ} (ha : A≠0) (hb : B≠0) (hc : C≠0)
    (sig : (7 ∣ x ∧ 7 ∣ y ∧ 113 ∣ z) ∨ (113 ∣ x ∧ 7 ∣ y ∧ 7 ∣ z) ∨
      (7 ∣ x ∧ 113 ∣ y ∧ 7 ∣ z)) (eq : A^x + B^y = C^z) : 1 < Finset.gcd {A,B,C} id :=
  VariableOrbitTwinFamily.multiples h hw laws tests (VariableOrbitTwinSevenRank.test h)
    (table h) (r:=47) ⟨24,rfl⟩ (by decide) (live h) ha hb hc sig eq

#print axioms tests
#print axioms integer
#print axioms integer_excluded
#print axioms beal

end
end Proofs.Beal.VariableOrbitTwinSeven
