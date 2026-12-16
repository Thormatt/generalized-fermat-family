module

public import Proofs.Beal.VariableOrbitShiftExtract
public import Proofs.Beal.VariableOrbitProjectRestricted
public import Proofs.Beal.VariableOrbitRankInfinityPower
public import Proofs.Beal.VariableOrbitProjectAxisLinear
public import Proofs.Beal.VariableOrbitJacobiEnter
import all Proofs.Beal.VariableOrbitProjectAxisSieve
import Mathlib.Tactic

/-! # Three deep branches from the initial slope and real power tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankCases
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableRealFactor
open VariableOrbitShiftPrimary (Tests)
open VariableOrbitJacobiLinear (Certificate)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    (odd : Odd q) (cp : q.Coprime (p-1)) (checks : Tests hv q)
    (slope : p<q → VariableAwaySlope.Sound p q)
    {l : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) l)
    {a b c : ℤ}

def Axis (p q : ℕ) (a b : ℤ) {K : Type*} [Field K] (z : K) : Prop :=
  (q:ℤ)^2 ∣ b ∧ ∃ k, VariableOrbitProjectAxisLinear.Data p q k a b z

def Equal (q : ℕ) (a b : ℤ) : Prop :=
  (q:ℤ)^2 ∣ a-b ∧ ∃ (e k : ℕ) (u : ℤ) (y : O B),
    a+b=(p:ℤ)^e*u^q ∧ (p:O B)^(2*k)*quadratic hv a b = (4-delta hv)*y^q

def Infinity (p q : ℕ) (a b : ℤ) {K : Type*} [Field K] (z : K) : Prop :=
  (q:ℤ)^2 ∣ a+b ∧ a+b≠0 ∧ VariableOrbitRankInfinityPower.Data p q a b z

include h hv odd base

theorem axis {k : ℕ} {y : O B} (nz : a*b*c≠0)
    (prim : Int.gcd (Int.gcd a b) c = 1) (eq : a^p+b^p=c^q)
    (factor : (p:O B)^(2*k)*quadratic hv a b = y^q) :
    VariableOrbitProjectAxisLinear.Data p q k a b v := by
  obtain ⟨nab,nc⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp nab
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have signed := VariableOrbitJacobiExtract.power hv h.odd odd cop base prim eq nc
  exact ⟨na,nb,VariableQuotient.linear_ne op hv eq nc,
    VariableOrbitProjectAxisLinear.linear hv op odd cop eq nc signed factor⟩

include cp checks slope

theorem branches (nz : a*b*c≠0) (prim : Int.gcd (Int.gcd a b) c = 1)
    (eq : a^p+b^p=c^q) :
    IsCoprime a b ∧ (Axis p q a b v ∨ Axis p q b a v ∨ Equal hv q a b ∨ Infinity p q a b v) := by
  have big : 2<q := by
    obtain ⟨j,hj⟩ := odd
    have := hq.out.two_le
    omega
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt big lt
    exact slope gt
  have nc := (mul_ne_zero_iff.mp nz).2
  have hf := VariableOrbitJacobiEnter.slope hv h odd sound base prim eq nc
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  obtain ⟨ab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors op odd prim eq nc
  have split := VariableScalarLift.integer_branches big (hq.out.coprime_iff_not_dvd.mp cop)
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
    · exact .inl ⟨db,_,axis h hv odd base nz prim eq factor⟩
    have swap : quadratic hv b a=quadratic hv a b := by unfold quadratic; ring
    rw [Int.gcd_comm a b] at prim
    rw [mul_comm a b] at nz
    rw [←swap] at factor
    exact .inr ⟨da,_,axis h hv odd base nz prim ((add_comm _ _).trans eq) factor⟩
  refine ⟨ab,?_⟩
  rcases split with ⟨_,depth,_⟩ | ⟨depth,ex⟩ | ⟨_,depth,_⟩ | ⟨depth,_,prod⟩
  · exact (ax depth).elim Or.inl (Or.inr ∘ Or.inl)
  · obtain ⟨y,hy⟩ := VariableOrbitShiftExtract.equal hv op cop ab eq cases ram idx' checks depth ex
    exact .inr (.inr (.inl ⟨depth,_,_,u,y,hs,hy⟩))
  · exact (ax depth).elim Or.inl (Or.inr ∘ Or.inl)
  refine .inr (.inr (.inr ⟨depth,sn,?_⟩))
  rcases cases with he|he
  · have np : ¬(p:ℤ) ∣ a+b := fun dv => Nat.zero_ne_one (he.symm.trans (ram.mpr dv))
    obtain ⟨m',idx₂⟩ := (VariableBranchCriterion.scale_of_coprime cp).2
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.unramified_root hv op cop checks.direct
      idx₂ ab eq np depth prod
    exact VariableOrbitRankInfinityPower.of_certificate hv h.odd odd cop base prim eq nc hy
  obtain ⟨y,hy⟩ := VariableOrbitRayAuxDirect.ramified_root hv op cop checks.direct
    ab eq (ram.mp he) depth prod
  exact VariableOrbitRankInfinityPower.of_certificate hv h.odd odd cop base prim eq nc
    (k:=0) (y:=y) (by simpa using hy)

#print axioms axis
#print axioms branches

end
end Proofs.Beal.VariableOrbitRankCases
