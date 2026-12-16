module

public import Proofs.Beal.VariableOrbitRankCases
public import Proofs.Beal.VariableOrbitTwinAxisExclude
public import Proofs.Beal.VariableOrbitTwinMinor
public import Proofs.Beal.VariableOrbitShiftPrimaryLaw
public import Proofs.Beal.VariableMultiples
import all Proofs.Beal.VariableOrbitProjectAxisSieve
import Mathlib.Tactic

/-! # Two split-axis readings and the two equal-branch scalar tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinTests
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

set_option synthInstance.maxHeartbeats 180000

open NumberField VariableCover VariableRealFactor
open VariableOrbitShiftPrimary (Tests)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankCases (Axis Infinity axis)
open VariableScalarLift (EqualException)
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRayOrbitSum (primitive)
open VariableSplitWitt (Shift)
open VariableMultiples (Excluded)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {w : ZMod q} (hw : IsPrimitiveRoot w p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 7≤p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (slope : VariableAwaySlope.Sound p q)
    (rank : count E h ≤ q)
    (linevis : ∀ {M : Type} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M),
      VariableOrbitLineRank.Visible E h hw i)
    (vis : ∀ u : (ZMod p)ˣ, Shift h .axis ho.out (primitive hw u.ne_zero))
    (equal : ¬ EqualException p q 0) (ramified : ¬ EqualException p q 1)

include h hv base slope equal ramified ho

/-- Keep the exponent of p in the equal branch until the two scalar checks.
Both axis branches remain available regardless of their scalar condition. -/
theorem branches (cp : q.Coprime (p-1)) (checks : Tests hv q)
    {a b c : ℤ} (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c=1) (eq : a^p+b^p=c^q) :
    IsCoprime a b ∧ (Axis p q a b v ∨ Axis p q b a v ∨ Infinity p q a b v) := by
  have large : 2<q := by
    obtain ⟨j,hj⟩ := ho.out
    have := hq.out.two_le
    omega
  have nc := (mul_ne_zero_iff.mp nz).2
  have hf := VariableOrbitJacobiEnter.slope hv h ho.out slope base prim eq nc
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  obtain ⟨ab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors op ho.out prim eq nc
  have split := VariableScalarLift.integer_branches large (hq.out.coprime_iff_not_dvd.mp cop)
    ab cases eq hs hf
  have sn : a+b≠0 := by
    rw [hs]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.out.ne_zero)) (pow_ne_zero q hu)
  obtain ⟨k,m,idx⟩ := VariableOrbitProjectRestricted.indices cp
  have idx' : (p-1)*(k*e)+e=q*(m*e) := by
    rw [←mul_assoc,←mul_assoc,←idx,add_mul,one_mul]
  have ax (depth : (q:ℤ)^2 ∣ a*b) : Axis p q a b v ∨ Axis p q b a v := by
    obtain ⟨y,factor⟩ := VariableOrbitShiftExtract.axis hv op cop ab eq cases ram idx' checks depth
    rcases VariableOrbitProjectAxisSieve.axis_or ab depth with db|da
    · exact .inl ⟨db,_,axis h hv ho.out base nz prim eq factor⟩
    have swap : quadratic hv b a=quadratic hv a b := by unfold quadratic; ring
    rw [Int.gcd_comm a b] at prim
    rw [mul_comm a b] at nz
    rw [←swap] at factor
    exact .inr ⟨da,_,axis h hv ho.out base nz prim ((add_comm _ _).trans eq) factor⟩
  refine ⟨ab,?_⟩
  rcases split with ⟨_,depth,_⟩ | ⟨_,ex⟩ | ⟨_,depth,_⟩ | ⟨depth,_,prod⟩
  · exact (ax depth).elim Or.inl (Or.inr ∘ Or.inl)
  · rcases cases with rfl|rfl
    · exact (equal ex).elim
    exact (ramified ex).elim
  · exact (ax depth).elim Or.inl (Or.inr ∘ Or.inl)
  refine .inr (.inr ⟨depth,sn,?_⟩)
  rcases cases with he|he
  · have np : ¬(p:ℤ) ∣ a+b := fun dv => Nat.zero_ne_one (he.symm.trans (ram.mpr dv))
    obtain ⟨m',idx₂⟩ := (VariableBranchCriterion.scale_of_coprime cp).2
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.unramified_root hv op cop checks.direct
      idx₂ ab eq np depth prod
    exact VariableOrbitRankInfinityPower.of_certificate hv h.odd ho.out cop base prim eq nc hy
  obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.ramified_root hv op cop checks.direct
    ab eq (ram.mp he) depth prod
  exact VariableOrbitRankInfinityPower.of_certificate hv h.odd ho.out cop base prim eq nc
    (k:=0) (y:=y) (by simpa using hy)

include E hw gen laws big rank linevis vis

theorem row
    (dvd : VariableOrbitBernoulliFinite.row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
    (inf : ∀ {a b : ℤ}, IsCoprime a b → (q:ℤ)^2 ∣ a+b → a+b≠0 →
      VariableOrbitRankInfinityPower.Data p q a b v → False) : Excluded p q := by
  have div : p ∣ q-1 := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one
    (hw.ne_zero hp.out.ne_zero))
  have lt := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.out.one_lt) div
  have cp := hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (show 0<p-1 by omega) (show p-1<q by omega))
  have cop : (p:ZMod q)≠1 := by
    intro e
    have y := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (by omega : p<q), ZMod.val_one] at y
    omega
  have pr := VariableOrbitShiftPrimaryLaw.primary (B:=B) laws h (by omega) cop dvd
  have test := VariableOrbitTwinMinor.test hw big
  intro a b c nz prim eq
  obtain ⟨ab,cases⟩ := branches h hv base slope equal ramified cp (pr.tests hv) nz prim eq
  rcases cases with ⟨db,k,x⟩ | ⟨da,k,x⟩ | ⟨depth,sn,data⟩
  · exact VariableOrbitTwinAxisExclude.exclude E h hv hw gen laws base rank linevis vis test ab db x
  · exact VariableOrbitTwinAxisExclude.exclude E h hv hw gen laws base rank linevis vis test
      ab.symm da x
  exact inf ab depth sn data

#print axioms branches
#print axioms row

end
end Proofs.Beal.VariableOrbitTwinTests
