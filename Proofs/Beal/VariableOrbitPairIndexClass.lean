module

public import Proofs.Beal.VariableOrbitPairRich
import Mathlib.Tactic

/-! # Every even index admits a fixed reduced progression with odd quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairIndexClass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitPairUniform (Sample)
open VariableOrbitPairSparse (Sound Ready)
open VariableOrbitPairJoint (Distributed)
open VariableOrbitPlaneThin (Clean)
open VariableOrbitNearFraction (EarlyFail)
open VariableOrbitCancelDensity (Pass)
open VariableOrbitMassPairs (Good)
variable {X v K M N s r i d p : ℕ} {P Q : Finset ℕ} {ε : ℝ}
set_option maxHeartbeats 2400000
open VariableOrbitPairLoss (Clear)
open VariableOrbitPairDiscard (Typical)
open VariableOrbitPairPartners (AtIndex Rich)

def Fits (i M s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≡ s [MOD M] → ∃ d : ℕ, p-1=i*d ∧ Odd d

theorem cop (even : Even i) : (i+1).Coprime (2*i) := by
  have h : Odd (i+1) := by obtain ⟨j,e⟩ := even;exact ⟨j,by omega⟩
  exact Nat.Coprime.mul_right h.coprime_two_right (by simp)

theorem compatible (hi : 0 < i) (dv : 2*i ∣ M) (cls : s ≡ i+1 [MOD 2*i]) :
    Fits i M s := by
  intro p pr h
  have m := (h.of_dvd dv).trans cls
  have ge : i+1 ≤ p := by
    by_contra! bad
    have y := (Nat.modEq_iff_dvd' bad.le).mp m
    have l := Nat.le_of_dvd (by omega : 0 < i+1-p) y
    have := pr.two_le
    omega
  obtain ⟨j,e⟩ := (Nat.modEq_iff_dvd' ge).mp m.symm
  refine ⟨2*j+1,?_,j,rfl⟩
  rw [mul_add,mul_one,show i*(2*j) = 2*i*j by ring]
  omega

theorem fits (hi : 0 < i) : Fits i (2*i) (i+1) :=
  compatible hi (dvd_refl _) (Nat.ModEq.refl _)

#print axioms cop
#print axioms fits

end
end Proofs.Beal.VariableOrbitPairIndexClass
