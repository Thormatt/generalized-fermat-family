module

public import Proofs.Beal.VariableOrbitOddSlopeGuide
public import Proofs.Beal.VariableOrbitRayAuxLaunch
public import Proofs.Beal.VariableOrbitJacobiFamily
import Mathlib.Tactic

/-! # Use a surviving large shift with only the occupied-line tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddReady
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableOrbitJacobiFamily (positive)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTraceProfile (Axis Infinity)
open VariableOrbitRaySmallTests (Early)
open VariableOrbitRaySmallCriterion (Witness)
open VariableOrbitRayReciprocity (Principal)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)
open VariableOrbitOddSlopeGuide (Period slope)
set_option maxHeartbeats 5500000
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

structure Data (p q : ℕ) [Fact p.Prime] [Fact q.Prime] where
  lt : q < p
  odd : Odd q
  g : ℕ
  gen : IsPrimitiveRoot (g:ZMod q) (q-1)
  w : GaloisField q (orderOf (q:ZMod p))
  hw : IsPrimitiveRoot w p

variable (D : Data p q)

include D in
theorem Data.large : 2<q := by
  have := hq.out.two_le
  obtain ⟨n,e⟩ := D.odd
  omega

include D in
theorem Data.range : VariableAwayFields.Range p q := ⟨D.lt.ne,D.large.trans D.lt⟩

/-- Explicit downstream hypotheses, independent of the mechanism giving
the initial polynomial identity. -/
def Remaining : Prop :=
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  VariableSlope.ScalarTests p q ∧
  VariableOrbitRayAuxDirect.Test hv q ∧
  Axis p q d₀ ∧ Infinity p q d₀ ∧
  (∀ t (i : U), Shift D.range t D.odd (primitive D.hw (Units.ne_zero i))) ∧
  (∀ t, Early E D.range hv t D.hw D.gen) ∧
  (∀ t, Witness E D.range hv t D.hw D.gen)

def Cross (p q : ℕ) : Prop :=
  ∀ {a b c : ℤ}, Int.gcd (Int.gcd a b) c = 1 → a^p+b^p=c^q → c ≠ 0 →
    VariableSlope.crossDifference q a b = 0

theorem apply (recip : Principal) (h : Remaining D) (cross : Cross p q) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,D.range.odd⟩
  let _ : Fact (Odd q) := ⟨D.odd⟩
  obtain ⟨scalar,real,axis,inf,vis,early,blocks⟩ := h
  have deg := GaloisField.finrank q (positive D.range).ne'
  apply VariableOrbitRaySmallCriterion.integer E D.range hv D.odd D.hw D.gen
  refine ⟨?_,deg.symm,VariableOrbitRayLinux.trace_pq recip p q _ E,?_,?_,vis,early,blocks⟩
  · intro a b c hg he hc
    exact VariableOrbitRayAuxLaunch.real_branches hv D.range D.large scalar real hg he hc
      (cross hg he hc)
  · rwa [deg]
  rwa [deg]

theorem integer (recip : Principal) (h : Remaining D) (period : Period p q) :
    Excluded p q :=
  apply D recip h (fun {_ _ _} => slope D.lt D.large period)

theorem multiples (recip : Principal) (h : Remaining D) (period : Period p q)
    {A W C x y z' : ℕ} (a : A≠0) (b : W≠0) (c : C≠0)
    (sig : (p ∣ x ∧ p ∣ y ∧ q ∣ z') ∨ (q ∣ x ∧ p ∣ y ∧ p ∣ z') ∨
      (p ∣ x ∧ q ∣ y ∧ p ∣ z'))
    (eq : A^x + W^y = C^z') : 1 < Finset.gcd {A,W,C} id :=
  VariableMultiples.multiples (integer D recip h period)
    (hp.out.odd_of_ne_two D.range.odd.ne') a b c sig eq

#print axioms apply
#print axioms integer
#print axioms multiples

end
end Proofs.Beal.VariableOrbitOddReady
