module

public import Proofs.Beal.VariableOrbitShiftEntry
import Mathlib.Tactic

/-! # Use the original exceptional sieves with direct real powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepArtin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor
open VariableOrbitShiftPrimary (Tests)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayTraceInteger (Entry)
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B] {v : B}
    (hv : IsPrimitiveRoot v p) (h : VariableAwayFields.Range p q)
    (odd : Odd q) (checks : Tests hv q)
    (slope : p<q → VariableAwaySlope.Sound p q)
    {W : ℕ → ℕ} (weights : Certificate q (-1:(ZMod p)ˣ) W)
    (sieve : VariableDiagonalSieve.Tests hv q)
include h odd checks slope weights sieve

theorem enter : Entry hv q := by
  have hl : 2 < q := by
    obtain ⟨j,hj⟩ := odd
    have := hq.out.two_le
    omega
  have sound : VariableAwaySlope.Sound p q := by
    rcases lt_or_gt_of_ne h.ne with lt|gt
    · exact VariableAwaySlope.of_lt hl lt
    exact slope gt
  intro a b c hg he hc
  have hf := VariableOrbitJacobiEnter.slope hv h odd sound weights hg he hc
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ := VariableSum.integer_factors op odd hg he hc
  have split := VariableScalarLift.integer_branches hl (hq.out.coprime_iff_not_dvd.mp cop)
    hab cases he hs hf
  apply VariableOrbitShiftEntry.branches hv h sieve.coprime checks he hc
  refine ⟨hab,e,u,cases,hs,ram,hu,?_⟩
  rcases split with ⟨rfl,depth,ex⟩ | ⟨depth,ex⟩ | good
  · exfalso
    obtain ⟨k,m,idx,no⟩ := sieve.axis ex
    obtain ⟨y,hy⟩ := VariableOrbitShiftExtract.axis hv op cop hab he cases ram idx checks depth
    rw [mul_one] at hs
    exact no hab hs ⟨y,by rw [one_mul,hy]⟩
  · exfalso
    rcases cases with rfl|rfl
    · have idx : (p-1)*0+0=q*0 := by simp
      obtain ⟨y,hy⟩ := VariableOrbitShiftExtract.equal hv op cop hab he (.inl rfl) ram idx
        checks depth ex
      simp only [mul_zero,pow_zero,one_mul] at hs hy
      exact sieve.diagonal ex hab hs ⟨y,hy⟩
    obtain ⟨k,m,idx,no⟩ := sieve.ramified ex
    rw [mul_one] at hs
    exact no hab hs (VariableOrbitShiftExtract.equal hv op cop hab he (.inr rfl)
      ram idx checks depth ex)
  exact good

#print axioms enter

end
end Proofs.Beal.VariableOrbitSweepArtin
