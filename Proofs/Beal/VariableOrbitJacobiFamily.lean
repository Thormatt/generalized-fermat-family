module

public import Proofs.Beal.VariableOrbitJacobiLinux
import Mathlib.Tactic

/-! # Canonical cyclotomic fields and residue degree for the variable-prime criterion -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiFamily
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableOrbitJacobiLinux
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

theorem positive (h : VariableAwayFields.Range p q) : 0<d₀ := by
  have nz : (q:ZMod p)≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.out.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm)
  exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p-1,Nat.sub_pos_of_lt hp.out.one_lt,ZMod.pow_card_sub_one_eq_one nz⟩)

theorem root (h : VariableAwayFields.Range p q) : ∃ w : K, IsPrimitiveRoot w p := by
  have divides : p ∣ Nat.card (K)ˣ := by
    rw [Nat.card_units,GaloisField.card q d₀ (positive h).ne']
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hq.out.pos),
      Nat.cast_pow,Nat.cast_one,pow_orderOf_eq_one,sub_self]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G:=(K)ˣ) p divides
  exact ⟨u,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

structure Data (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  large : 5≤p
  range : VariableAwayFields.Range p q
  odd : Odd q
  g : ℕ
  gen : IsPrimitiveRoot (g:ZMod q) (q-1)
  w : GaloisField q (orderOf (q:ZMod p))
  hw : IsPrimitiveRoot w p
  L : ℕ → ℕ

variable (D : Data p q)

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

def Tests : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  Certificate q (-1:U) D.L ∧
  (p<q → VariableAwaySlope.Sound p q) ∧
  VariableDiagonalSieve.Tests hv q ∧
  (∃ (d : DigitData p q) (A : ZMod p → ZMod q) (c : ZMod q), Dual (vector d) A c) ∧
  (∃ y : ZMod p, score q d₀ y≠0) ∧
  (∀ t (i : U), Shift D.range t D.odd (primitive D.hw (Units.ne_zero i))) ∧
  (∀ t, Early E D.range hv t D.hw D.gen) ∧
  (∀ t, Witness E D.range hv t D.hw D.gen)

variable (laws : Laws)
include laws

theorem integer (H : Tests D) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  obtain ⟨weights,slope,sieve,digits,axis,vis,early,blocks⟩ := H
  apply VariableOrbitJacobiLinux.integer E D.range hv D.odd D.hw D.gen (L:=D.L) laws D.large
  have degree := GaloisField.finrank q (positive D.range).ne'
  refine ⟨weights,slope,sieve,digits,degree.symm,?_,vis,early,blocks⟩
  rw [degree]
  exact axis

theorem multiples (H : Tests D) {A W C x y z' : ℕ}
    (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableMultiples.multiples (integer D laws H)
    (hp.out.odd_of_ne_two D.range.odd.ne') a b c sig eq

#print axioms root
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitJacobiFamily
