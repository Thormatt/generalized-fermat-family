module

public import Proofs.Beal.VariableOrbitSweepPass
public import Proofs.Beal.VariableOrbitSweepArtin
import Mathlib.Tactic

/-! # All composite certificates with just the two unramified laws -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepTwoLaws
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitCompositeFamily (Tests)
open VariableOrbitRayOrbitSum (primitive)
open VariableMultiples (Excluded)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B

local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

theorem integer (laws : Laws) (test : Tests p q) : Excluded p q := by
  have h := test.common.range
  have odd := test.common.odd
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,h.odd⟩
  let _ : Fact (Odd q) := ⟨odd⟩
  have large : 2 < q := by
    obtain ⟨k,hk⟩ := odd
    have := hq.out.two_le
    omega
  have rows := (VariableOrbitBernoulliLinear.criterion h.ne.symm h.odd odd).mp
    (VariableOrbitSweepPass.linear test)
  have primary : VariableOrbitShiftPrimary.Primary q B :=
    VariableOrbitShiftPrimaryLaw.primary laws h large rows.1 rows.2.1
  obtain ⟨W,base⟩ := test.weights
  obtain ⟨g,gen⟩ := VariableOrbitCompositeFamily.primitive_generator q
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root h
  have ord := (GaloisField.finrank q (VariableOrbitJacobiFamily.positive h).ne').symm
  have degree := VariableOrbitSweepPass.odd test
  have axis := (VariableOrbitJacobiAxisTest.criterion h.ne.symm odd rfl base).mpr test.axis
  intro a b c nz cop
  exact VariableOrbitRayTraceChecklist.integer E h hv odd hw gen
    ⟨VariableOrbitSweepArtin.enter hv h odd (primary.tests hv) test.common.slope
      base test.common.sieve,ord,VariableOrbitRayLinux.trace_pq laws.artin p q _ E,
      ord ▸ axis,VariableOrbitJacobiInfinity.conjugation h.odd odd (ord ▸ degree) ord base,
      fun t i => test.common.visible t (primitive hw (Units.ne_zero i)),
      VariableOrbitShiftReady.inputs E h hv hw gen laws ord base test.common.table⟩ nz cop

theorem multiples (laws : Laws) (test : Tests p q) {A D C x y z : ℕ}
    (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableMultiples.multiples (p:=p) (q:=q)
    (fun nz prim => integer laws test nz prim)
    (hp.out.odd_of_ne_two test.common.range.odd.ne') ha hd hc sig eq

#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitSweepTwoLaws
