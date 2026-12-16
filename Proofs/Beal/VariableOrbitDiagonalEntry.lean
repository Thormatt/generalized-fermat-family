module

public import Proofs.Beal.VariableOrbitDiagonalRestricted
public import Proofs.Beal.VariableOrbitJacobiEnter
import Mathlib.Tactic

/-! # Enter the three real branches from the restricted diagonal tests -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitDiagonalEntry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableCusp VariableDetection VariableRealFactor
open VariableMultiples VariableAwayJointUnits VariableRealUnit VariableQuotient
open VariableSubstitution VariableSlopeSieve
open VariableSieveCriterion (Branches)
open VariableTwoSubfields (branchTests minusNumerator fixedAtQ no_inverted_of_minus norm_classes)
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)


open VariableAwayFields (Range)
open VariableBranchCriterion (scale_of_coprime)

section Roots
variable [IsCyclotomicExtension {p} ℚ K]
include hz

omit [IsCyclotomicExtension {p} ℚ K] in
theorem alternatives (h : Range p q) (hl : 2 < q)
    (sieve : VariableOrbitDiagonalRestricted.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0)
    (hf : VariableSlope.crossDifference q a b=0) :
    VariableSum.Alternatives p q a b := by
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
  have hqo := hq.out.odd_of_ne_two hl.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors hpo hqo hg he hc
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have split := VariableScalarLift.integer_branches hl (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hf
  refine ⟨hab,e,u,cases,hs,ram,hu,?_⟩
  rcases split with ⟨rfl,ha,bad⟩ | ⟨ha,bad⟩ | good
  · rw [mul_one] at hs
    exact (rule_out_axis hz (sieve.axis bad) hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  · rcases cases with rfl|rfl
    · have hram : ¬ (p:ℤ) ∣ a+b := fun d => Nat.zero_ne_one (ram.mpr d)
      simp only [mul_zero,pow_zero,one_mul] at hs
      exact (sieve.diagonal bad hab hs ha (VariableDiagonalSieve.equal_root hz
        hpo classes detect hab he hram ha)).elim
    rw [mul_one] at hs
    exact (VariableOrbitDiagonalRestricted.rule_out_ramified hz (sieve.ramified bad)
      hpo cop classes detect hab he (ram.mp rfl) hs ha).elim
  exact good

omit [IsCyclotomicExtension {p} ℚ K] in
theorem real_branches (h : Range p q) (hl : 2 < q)
    (sieve : VariableOrbitDiagonalRestricted.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0)
    (hf : VariableSlope.crossDifference q a b=0) :
    RealBranches hz q a b := by
  obtain ⟨hab,e,u,cases,hs,ram,hu,branches⟩ :=
    alternatives hz h hl sieve classes detect hg he hc hf
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hQ := quadratic_ne_zero hz hpo he hc
  have q0 := hq.out.ne_zero
  refine ⟨hab,u,?_⟩
  rcases branches with ⟨rfl,ha,hq'⟩ | ⟨hd,hq',hn⟩
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨y,hy⟩ := axis_root hz hpo classes detect hab he hp' ha
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0]),.inl ⟨hp',ha,hq',hs,hy⟩⟩
  rcases cases with rfl | rfl
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨m,hm⟩ := (scale_of_coprime sieve.coprime).2
    obtain ⟨y,hy⟩ := unramified_root hz hpo cop classes detect hm hab he hp' hd hn
    have hne := mul_ne_zero (pow_ne_zero (2*scale p q)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : O K) ≠ 0)) hQ
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hne (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inl ⟨hp',hd,hq',hn,hs,hy⟩)⟩
  · have hp' := ram.mp rfl
    obtain ⟨y,hy⟩ := ramified_root hz hpo cop classes detect hab he hp' hd hn
    rw [mul_one] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inr ⟨hp',hd,hq',hn,hs,hy⟩)⟩


theorem enter (h : Range p q) (odd : Odd q)
    (slope : p < q → VariableAwaySlope.Sound p q)
    {L : ℕ → ℕ} (test : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) L)
    (sieve : VariableOrbitDiagonalRestricted.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K) :
    VariableOrbitRayTraceInteger.Entry hz q := by
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := odd
    omega
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt large lt
    exact slope gt
  intro a b c hg he hc
  exact real_branches hz h large sieve classes detect hg he hc
    (VariableOrbitJacobiEnter.slope hz h odd sound test hg he hc)

end Roots

#print axioms alternatives
#print axioms enter

#print axioms real_branches

end
end Proofs.Beal.VariableOrbitDiagonalEntry
