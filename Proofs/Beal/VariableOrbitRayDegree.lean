module

public import Proofs.Beal.VariableOrbitRayTrace
public import Proofs.Beal.VariableSplitSamples
import Mathlib.Tactic

/-! # Full-degree residue motion from the normalized disk moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayDegree
open Finset VariableCharacter VariableCusp VariableSplitSamples
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500

variable {q g : ℕ} [hq : Fact q.Prime] {K L : Type*} [Field K] [Field L] [CharP L q]
  [Finite K] [Algebra (ZMod q) K]
  {incl : K →+* L} {γ E a : K} {v : ℕ → K}

variable {R : Type*} [CommRing R] {π : R →+* L} {x : R}

theorem difference {I : Type*} [Fintype I] (hg : 2*g+1=q) (origin : π x = -(incl γ)^2)
    (s : I → R) (w : I → ℤ)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = incl (a*v j)) :
    (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i)))^(Nat.card K) -
      (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i))) =
      -2*shift q (incl E)*incl (algebraMap (ZMod q) K
        (Algebra.trace (ZMod q) K (a*transport γ v 0))) := by
  have h (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => incl γ*π (s i)) (moment q j) = incl (a*transport γ v j) := by
    rw [transport_sum hg origin s w j (by omega),mom j (by omega)]
    simp only [transport,map_mul,map_pow]
    ring
  simpa only [combine,zsmul_eq_mul] using VariableOrbitRayTrace.difference
    incl univ w (fun i => incl γ*π (s i)) E (v:=fun j => a*transport γ v j) h

/-- A single choice of samples simultaneously realizes every initial
branch shift. No nonzero multiplier or resultant test is required. -/
theorem prepare [Fintype L] (solves : Solves q incl)
    (hg : 2*g+1=q) (surj : Function.Surjective π) (nz : γ ≠ 0)
    (origin : π x = -(incl γ)^2) (v : ℕ → K) (a : K) :
    ∃ (s : L → R) (w : L → ℤ) (b : Fin g → R),
      (∀ i, Safe (incl γ*π (s i))) ∧
      (∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = incl (a*v j)) ∧
      Function.Injective (fun i => π (b i)^2) ∧ (∀ i, Safe (incl γ*π (b i))) ∧
      ∀ E : K,
        (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i)))^(Nat.card K) -
          (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i))) =
          -2*shift q (incl E)*incl (algebraMap (ZMod q) K
        (Algebra.trace (ZMod q) K (a*transport γ v 0))) := by
  have nz' := (map_ne_zero incl).mpr nz
  obtain ⟨s,w,safe,mom⟩ := samples hg surj nz' origin (fun j => incl (a*v j))
    (by simpa only [map_mul] using solves (γ*(a*v 0)))
  obtain ⟨b,inj,safe'⟩ := centers hg surj nz' solves.one
  exact ⟨s,w,b,safe,mom,inj,safe',fun _ => difference hg origin s w mom⟩

#print axioms difference
#print axioms prepare
end
end Proofs.Beal.VariableOrbitRayDegree
