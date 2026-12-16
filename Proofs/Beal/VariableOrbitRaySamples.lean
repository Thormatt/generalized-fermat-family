module

public import Proofs.Beal.VariableOrbitRayDifference
public import Proofs.Beal.VariableSplitSamples
import Mathlib.Tactic

/-! # Exact residue motion from the normalized disk moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySamples
open Finset VariableCharacter VariableCusp VariableSplitSamples
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500

variable {q g : ℕ} [hq : Fact q.Prime] {K L : Type*} [Field K] [Field L] [CharP L q]
  {incl : K →+* L} {γ E a : K} {v : ℕ → K}

/-- Only the shift and the normalized moments have to be fixed. -/
structure Stable (q : ℕ) (incl : K →+* L) (γ E a : K) (v : ℕ → K) : Prop where
  shift_eq : (shift q (incl E))^q=shift q (incl E)
  normalized : ∀ j < q/2, (incl (a*transport γ v j))^q = incl (a*transport γ v j)

theorem prime (q : ℕ) [Fact q.Prime] [CharP L q] (incl : K →+* L)
    (γ E a : K) (v : ℕ → K) (fixed : ∀ x : K, x^q=x) :
    Stable q incl γ E a v := by
  constructor
  · apply VariableOrbitRayDifference.shift_fixed
    rw [←map_pow,fixed]
  · intro j _
    rw [←map_pow,fixed]

variable {R : Type*} [CommRing R] {π : R →+* L} {x : R}

theorem difference {I : Type*} [Fintype I] (hg : 2*g+1=q) (origin : π x = -(incl γ)^2)
    (s : I → R) (w : I → ℤ)
    (mom : ∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = incl (a*v j))
    (stable : Stable q incl γ E a v) :
    (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i)))^q -
      (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i))) =
      -2*shift q (incl E)*incl (a*transport γ v 0) := by
  have h (j : ℕ) (hj : j < q/2) :
      combine univ w (fun i => incl γ*π (s i)) (moment q j) = incl (a*transport γ v j) := by
    rw [transport_sum hg origin s w j (by omega),mom j (by omega)]
    simp only [transport,map_mul,map_pow]
    ring
  simpa only [combine,zsmul_eq_mul] using VariableOrbitRayDifference.difference
    univ w (fun i => incl γ*π (s i)) (incl E) (v:=fun j => incl (a*transport γ v j))
      h stable.shift_eq stable.normalized

/-- A single choice of samples simultaneously realizes every admissible
branch shift. No nonzero multiplier or resultant test is required. -/
theorem prepare [Fintype L] (solves : Solves q incl)
    (hg : 2*g+1=q) (surj : Function.Surjective π) (nz : γ ≠ 0)
    (origin : π x = -(incl γ)^2) (v : ℕ → K) (a : K) :
    ∃ (s : L → R) (w : L → ℤ) (b : Fin g → R),
      (∀ i, Safe (incl γ*π (s i))) ∧
      (∀ j < g, ∑ i, w i • coordinate q g (π x) (π (s i)) j = incl (a*v j)) ∧
      Function.Injective (fun i => π (b i)^2) ∧ (∀ i, Safe (incl γ*π (b i))) ∧
      ∀ E : K, Stable q incl γ E a v →
        (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i)))^q -
          (∑ i, w i • signedDigit q (incl E) (incl γ*π (s i))) =
          -2*shift q (incl E)*incl (a*transport γ v 0) := by
  have nz' := (map_ne_zero incl).mpr nz
  obtain ⟨s,w,safe,mom⟩ := samples hg surj nz' origin (fun j => incl (a*v j))
    (by simpa only [map_mul] using solves (γ*(a*v 0)))
  obtain ⟨b,inj,safe'⟩ := centers hg surj nz' solves.one
  exact ⟨s,w,b,safe,mom,inj,safe',fun _ h => difference hg origin s w mom h⟩

#print axioms prime
#print axioms difference
#print axioms prepare
end
end Proofs.Beal.VariableOrbitRaySamples
