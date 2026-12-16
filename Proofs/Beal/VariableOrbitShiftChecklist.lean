module

public import Proofs.Beal.VariableOrbitShiftSieve
public import Proofs.Beal.VariableOrbitShiftFamily
public import Proofs.Beal.VariableOrbitUniversalOrder
import Mathlib.Tactic

/-! # A variable prime exclusion with no Fermat quotient tests or axis score -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftChecklist
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiInterior (Laws)
open VariableOrbitProgressionFamily (Linear)
open VariableOrbitUniversalCyclotomic (Visible)
open VariableMultiples (Excluded)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "B" => CyclotomicField p ℚ
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B
local notation "d₀" => orderOf (q:ZMod p)
local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

set_option maxHeartbeats 5300000
set_option maxRecDepth 9500

structure Range (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop where
  left : 7≤p
  right : 7≤q
  ne : p≠q
  nonsplit : 1<orderOf (q:ZMod p)
  degree : Odd (orderOf (q:ZMod p))
  slope : p<q → VariableAwaySlope.Sound p q

theorem Range.away (h : Range p q) : VariableAwayFields.Range p q :=
  ⟨h.ne.symm,by have := h.left;omega⟩

theorem Range.odd (h : Range p q) : Odd q :=
  hq.out.odd_of_ne_two (by have := h.right;omega)

def Tests (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  ∃ h : Range p q, Linear p q ∧ Visible h.away h.odd

theorem coprime (h : Range p q) (lin : Linear p q) : q.Coprime (p-1) := by
  have ne := VariableOrbitUniversalOrder.necessary h.away.odd h.odd lin
  refine hq.out.coprime_iff_not_dvd.mpr fun dv => ne ?_
  have z := (ZMod.natCast_eq_zero_iff (p-1) q).mpr dv
  rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,sub_eq_zero] at z
  exact z

theorem integer (laws : Laws) (H : Tests p q) : Excluded p q := by
  obtain ⟨h,lin,vis⟩ := H
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,h.away.odd⟩
  obtain ⟨d,A,c,dual⟩ := lin.digits
  obtain ⟨L,test⟩ := lin.weights
  have art : VariableOrbitRayAuxArtin.Laws := ⟨laws.base.artin,laws.detect⟩
  have large : 2<q := by have := h.right;omega
  have unit := VariableOrbitRayUnitFoldTest.test hv h.ne.symm large d dual
  have sieve := (VariableOrbitShiftSieve.both hv h.away h.odd art h.left h.right
    h.nonsplit h.degree (coprime h lin) test (lin.table h.ne) vis h.slope unit).2
  have common : VariableOrbitDiagonalFamily.Common p q :=
    ⟨by have := h.left;omega,h.away,h.odd,h.slope,sieve,lin.digits,vis,lin.table h.ne⟩
  intro a b c nz gcd
  exact VariableOrbitShiftFamily.integer laws common lin.weights h.degree
    (fun {_ _ _} ab db data => VariableOrbitShiftAxis.exclude hv h.away h.odd art
      h.left h.degree test (lin.table h.ne) (vis .axis) ab db data) nz gcd

theorem multiples (laws : Laws) (H : Tests p q) {A W C x y z : ℕ}
    (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z) ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z) ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z))
    (eq : A^x + W^y = C^z) : 1 < Finset.gcd {A,W,C} id := by
  have big : 2<p := by obtain ⟨h,_⟩ := H;exact h.away.odd
  exact VariableMultiples.multiples (integer laws H) (hp.out.odd_of_ne_two big.ne') a b c sig eq

#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitShiftChecklist
