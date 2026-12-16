module

public import Proofs.Beal.VariableOrbitJacobiExtract
public import Proofs.Beal.VariableOrbitJacobiBelow
import Mathlib.Tactic

/-! # Arbitrary residue degree entry via all mixed Jacobi sums -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiEnter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiLinear
open VariableQuotient (j jO)
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableAwayFields (Range)
open VariableOrbitRayQuotientAction (X)
open VariableRealFactor (NormClasses)
open VariableRealUnit (UnitDetection)
open VariableOrbitRayTraceInteger (Entry)
variable [hq : Fact q.Prime]
include hz

theorem slope (h : Range p q) (odd : Odd q) (sound : VariableAwaySlope.Sound p q)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c=1) (he : a^p+b^p=c^q) (hc : c≠0) :
    VariableSlope.crossDifference q a b=0 := by
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hp' := hp.out.odd_of_ne_two h.odd.ne'
  obtain ⟨hab,e,u,_,cases,hs,_⟩ := VariableSum.integer_factors hp' odd hg he hc
  have hy := VariableOrbitJacobiExtract.power hz h.odd odd cop test hg he hc
  have hd := VariableBothFrobenius.cross_dvd hz h.ne h.odd hab hy
  exact sound hab cases he hs hd

theorem enter (h : Range p q) (odd : Odd q) (sound : VariableAwaySlope.Sound p q)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    (sieve : VariableDiagonalSieve.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K) : Entry hz q := by
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := odd
    omega
  intro a b c hg he hc
  exact VariableOrbitRaySlope.real_branches hz h large sieve classes detect hg he hc
    (slope hz h odd sound test hg he hc)

theorem automatic (h : Range p q) (odd : Odd q) (lt : q < p)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    (sieve : VariableDiagonalSieve.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K) : Entry hz q := by
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := odd
    omega
  intro a b c hg he hc
  exact enter hz h odd
    (VariableAwaySlope.of_lt large lt) test sieve classes detect hg he hc

#print axioms automatic

#print axioms slope
#print axioms enter

end
end Proofs.Beal.VariableOrbitJacobiEnter
