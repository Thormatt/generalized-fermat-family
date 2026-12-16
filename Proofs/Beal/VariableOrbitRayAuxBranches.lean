module

public import Proofs.Beal.VariableOrbitRayAuxRoots
public import Proofs.Beal.VariableOrbitRaySlope
import Mathlib.Tactic

/-! # The real branches with restricted unit detection on the scalar locus -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxBranches
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableRealUnit VariableUnits
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] {z : K} (hz : IsPrimitiveRoot z p)
open VariableOrbitRayAuxDetect (Detect)
open VariableAwayFields (Range)
include hz

/- This follows VariableOrbitRaySlope.real_branches after removing the
exceptional scalar lines. All three root extractions use restricted detection. -/
theorem real_branches (h : Range p q) (hl : 2 < q)
    (scalar : VariableSlope.ScalarTests p q)
    (classes : NormClasses q K) (detect : Detect hz q)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p = c^q) (hc : c ≠ 0)
    (hf : VariableSlope.crossDifference q a b=0) :
    RealBranches hz q a b := by
  have hpo := hp.out.odd_of_ne_two h.odd.ne'
  obtain ⟨hab,e,u,_,cases,hs,ram,_,_,hu,_⟩ :=
    VariableSum.integer_factors hpo (hq.out.odd_of_ne_two hl.ne') hg he hc
  have branches := VariableSlope.integer_branches hl scalar hab cases he hs hf
  have cop := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  have hQ := quadratic_ne_zero hz hpo he hc
  have q0 := hq.out.ne_zero
  refine ⟨hab,u,?_⟩
  rcases branches with ⟨rfl,ha,hq'⟩ | ⟨hd,hq',hn⟩
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxRoots.axis_root hz hpo classes detect hab he hp' ha
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0]),.inl ⟨hp',ha,hq',hs,hy⟩⟩
  rcases cases with rfl | rfl
  · have hp' : ¬ (p : ℤ) ∣ a+b := fun h => Nat.zero_ne_one (ram.mpr h)
    obtain ⟨m,hm⟩ := (scale_spec hl scalar).2
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxRoots.unramified_root hz hpo cop classes detect hm hab he hp' hd hn
    have hne := mul_ne_zero (pow_ne_zero (2*scale p q)
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : O K) ≠ 0)) hQ
    simp only [mul_zero,pow_zero,one_mul] at hs
    exact ⟨y,hu,fun h => hne (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inl ⟨hp',hd,hq',hn,hs,hy⟩)⟩
  · have hp' := ram.mp rfl
    obtain ⟨y,hy⟩ := VariableOrbitRayAuxRoots.ramified_root hz hpo cop classes detect hab he hp' hd hn
    rw [mul_one] at hs
    exact ⟨y,hu,fun h => hQ (by rw [hy,h,zero_pow q0,mul_zero]),
      .inr (.inr ⟨hp',hd,hq',hn,hs,hy⟩)⟩

#print axioms real_branches

end
end Proofs.Beal.VariableOrbitRayAuxBranches
