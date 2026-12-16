module

public import Proofs.Beal.VariableOrbitJacobiNonsplit
public import Proofs.Beal.VariableOrbitRayTraceChecklist
import Mathlib.Tactic

/-! # Conjugation weights remove the minus-class and ordinary slope tests below the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiBelow
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ
open VariableOrbitJacobiInterface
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

theorem automatic (h : Range p q) (odd : Odd q) (lt : q < p)
    {L : ℕ → ℕ} (test : Certificate q (-1:U) L)
    (sieve : VariableDiagonalSieve.Tests hz q)
    (classes : NormClasses q K) (detect : UnitDetection q K) : Entry hz q := by
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := odd
    omega
  intro a b c hg he hc
  exact VariableOrbitJacobiNonsplit.enter hz h odd
    (VariableAwaySlope.of_lt large lt) test sieve classes detect hg he hc

#print axioms automatic

end
end Proofs.Beal.VariableOrbitJacobiBelow
