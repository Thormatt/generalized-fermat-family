module

public import Proofs.Beal.VariableOrbitCompositeKill
public import Proofs.Beal.VariableOrbitJacobiSmall
import Mathlib.Tactic

/-! # A two-prime criterion with all tame weights discharged by finite Jacobi tables -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiFamily (Data positive)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)
open VariableFoldedMatrix (DigitData)
open VariableOrbitJacobiAxisFold (score)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRaySmallTests (Early)
open VariableOrbitRaySmallCriterion (Witness)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)
set_option maxHeartbeats 5600000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "K" => GaloisField q d₀
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ


open VariableOrbitJacobiInterior (Laws)
open VariableOrbitCompositeKill (Table)

theorem primitive_generator (q : ℕ) [Fact q.Prime] : ∃ g : ℕ, IsPrimitiveRoot (g:ZMod q) (q-1) := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hx
  refine ⟨(x:ZMod q).val,?_⟩
  rw [ZMod.natCast_zmod_val]
  exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hx)

/-- The shared hypotheses. The mixed table consists of one inverse for each
even tame weight strictly between one and q−1. -/
structure Common (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  large : 5≤p
  range : VariableAwayFields.Range p q
  odd : Odd q
  slope : p<q → VariableAwaySlope.Sound p q
  sieve : VariableDiagonalSieve.Tests (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)) q
  digits : ∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c
  visible : ∀ t {w : GaloisField q (orderOf (q:ZMod p))} (hw : IsPrimitiveRoot w p),
    Shift range t odd hw
  table : Table range.ne.symm

structure Tests (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  common : Common p q
  weights : ∃ W, Certificate q (-1:(ZMod p)ˣ) W
  axis : ∃ y : ZMod p, score q (orderOf (q:ZMod p)) y≠0

theorem small (H : Common p q) (size : p≤47) (degree : Odd d₀)
    (e : p=11 → q≠3) (f : p=23 → q≠3) : Tests p q := by
  have large := H.range.odd
  have ne := H.range.ne.symm
  obtain ⟨W,test⟩ := VariableOrbitJacobiAxisDenominator.certificate large size ne H.odd rfl degree f
  have axis := (VariableOrbitJacobiAxisClassify.criterion large size ne H.odd rfl).mpr ⟨degree,e,f⟩
  exact ⟨H,⟨W,test⟩,(VariableOrbitJacobiAxisTest.criterion ne H.odd rfl test).mp axis⟩

variable (laws : Laws)
include laws

theorem middle (D : Data p q) (table : Table D.range.ne.symm) (t : VariableCusp.Branch) :
    VariableOrbitJacobiInterior.Empty D t := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  intro l c low high
  exact VariableOrbitCompositeKill.clear E D.range D.hw (GaloisField.finrank q
    (positive D.range).ne').symm hv t D.gen laws.base.artin laws.detect table low high

theorem integer (H : Tests p q) : Excluded p q := by
  obtain ⟨H,⟨W,test⟩,axis⟩ := H
  obtain ⟨g,gen⟩ := primitive_generator q
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root H.range
  let D : Data p q := ⟨H.large,H.range,H.odd,g,gen,w,hw,W⟩
  apply VariableOrbitJacobiInterior.integer D laws
  exact ⟨test,H.slope,H.sieve,H.digits,axis,fun t i => H.visible t (primitive hw (Units.ne_zero i)),
    fun t => VariableOrbitJacobiInterior.middle D t (middle laws D H.table t)⟩

theorem multiples (H : Tests p q) {A W C x y z' : ℕ}
    (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableMultiples.multiples (integer laws H)
    (hp.out.odd_of_ne_two H.common.range.odd.ne') a b c sig eq

#print axioms primitive_generator
#print axioms small
#print axioms middle
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitCompositeFamily
