module

public import Proofs.Beal.VariableOrbitTwinExclude
public import Proofs.Beal.VariableOrbitLineSquare
public import Proofs.Beal.VariableOrbitCompositeFamily
import Mathlib.Tactic

/-! # A split-prime family from one visible Jacobi digit and a simple determinant defect -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableMultiples (Excluded)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableScalarLift (EqualException)
open VariableOrbitCompositeFamily (primitive_generator)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomDifference (score)

set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 10000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (h : VariableAwayFields.Range p q) {w : ZMod q} (hw : IsPrimitiveRoot w p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local instance cyclo (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

structure Tests : Prop where
  big : 7 ≤ p
  base : ∃ W, Certificate q (-1:(ZMod p)ˣ) W
  real : row p q (q-1) ∣ P p q
  slope : VariableAwaySlope.Sound p q
  equal : ¬ EqualException p q 0
  ramified : ¬ EqualException p q 1
  axis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero)
  infinity : VariableOrbitTwinBright.Test p w

variable (laws : Laws) (c : Tests h hw)
include laws c

theorem integer (rank : count E h ≤ q)
    (vis : ∀ {M : Type} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M),
      VariableOrbitLineRank.Visible E h hw i) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,h.odd⟩
  obtain ⟨g,gen⟩ := primitive_generator q
  obtain ⟨W,base⟩ := c.base
  intro a b d nz prim
  exact VariableOrbitTwinExclude.signed E h (IsCyclotomicExtension.zeta_spec p ℚ B)
    hw gen laws c.big base c.slope rank vis c.axis c.equal c.ramified c.real c.infinity nz prim

variable {ℓ r : ℕ} [Fact ℓ.Prime]

theorem visible (rank : count E h ≤ q) (t : Table (p*q) q ℓ)
    (ev : Even (r+1)) (low : r+3≤q) (hit : score t r w ≠ 0) : Excluded p q := by
  intro a b d nz prim
  exact integer h hw laws c rank
    (fun i => VariableOrbitLineTable.visible E h hw i ho.out t ev low hit) nz prim

theorem criterion (test : VariableOrbitLineCorank.Test h)
    (t : Table (p*q) q ℓ) (ev : Even (r+1)) (low : r+3≤q) (hit : score t r w ≠ 0) :
    Excluded p q := by
  have div : p ∣ q-1 := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one
    (hw.ne_zero hp.out.ne_zero))
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) div
  have cop : (p:ZMod q)≠1 := by
    intro e
    have y := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : p<q), ZMod.val_one] at y
    have := h.odd
    omega
  intro a b d nz prim
  exact visible h hw laws c (VariableOrbitLineCorank.rank h E cop test) t ev low hit nz prim

theorem multiples (test : VariableOrbitLineCorank.Test h)
    (t : Table (p*q) q ℓ) (ev : Even (r+1)) (low : r+3≤q) (hit : score t r w ≠ 0)
    {A D C x y z : ℕ} (ha : A≠0) (hd : D≠0) (hc : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z)) (eq : A^x + D^y = C^z) : 1 < Finset.gcd {A,D,C} id :=
  VariableMultiples.multiples (p:=p) (q:=q)
    (fun nz prim => criterion h hw laws c test t ev low hit nz prim)
    (hp.out.odd_of_ne_two h.odd.ne') ha hd hc sig eq

#print axioms integer
#print axioms visible
#print axioms criterion
#print axioms multiples

end
end Proofs.Beal.VariableOrbitTwinFamily
