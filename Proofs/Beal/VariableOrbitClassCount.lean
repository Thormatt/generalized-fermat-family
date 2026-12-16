module

public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.Tactic

/-! # Ideal counts in a prescribed class with a finite prime sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassCount
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain Filter Topology Finset
open scoped nonZeroDivisors Real Classical
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "I₀" => (Ideal R)⁰
local notation "X" => HeightOneSpectrum R
local notation "Cl" => ClassGroup R

def nrm (I : I₀) : ℝ := Ideal.absNorm I.val
def prime (P : X) : I₀ := ⟨P.asIdeal,mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩

theorem nrm_pos (I : I₀) : 0 < nrm I :=
  Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)

theorem nrm_ge (I : I₀) : 1 ≤ nrm I := by
  unfold nrm
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

theorem nrm_prime (P : X) : 1 < nrm (prime P) := by
  refine lt_of_le_of_ne (nrm_ge _) ?_
  intro h
  have one : Ideal.absNorm P.asIdeal=1 := by
    change (1:ℝ)=(Ideal.absNorm P.asIdeal:ℝ) at h
    exact_mod_cast h.symm
  exact P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp one)

theorem nrm_mul (I J : I₀) : nrm (I*J)=nrm I*nrm J := by
  simp only [nrm,Submonoid.coe_mul,map_mul,Nat.cast_mul]

def bounded (K : Type*) [Field K] [NumberField K] (s : ℝ) : Finset (Ideal (𝓞 K))⁰ :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le₀ (S:=𝓞 K) ⌊s⌋₊).toFinset).filter
    (fun I => nrm I ≤ s)

theorem mem_bounded {I : I₀} {s : ℝ} : I ∈ bounded K s ↔ nrm I ≤ s := by
  simp only [bounded,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,and_iff_right_iff_imp]
  exact fun h => Nat.le_floor h

variable {bad : Set (HeightOneSpectrum (𝓞 K))}
def clean (S : Finset ↥bad) (I : I₀) : Prop :=
  ∀ P : ↥bad, P ∈ S → ¬ (prime P.val ∣ I)

def ideals (S : Finset ↥bad) (C : ClassGroup (𝓞 K)) (s : ℝ) : Finset I₀ :=
  (bounded K s).filter fun I => ClassGroup.mk0 I=C ∧ clean S I

theorem member {S : Finset ↥bad} {C : ClassGroup (𝓞 K)} {s : ℝ} {I : I₀} :
    I ∈ ideals S C s ↔ nrm I ≤ s ∧ ClassGroup.mk0 I=C ∧ clean S I := by
  rw [ideals,mem_filter,mem_bounded]

theorem empty_count (bad : Set (HeightOneSpectrum (𝓞 K))) (C : ClassGroup (𝓞 K)) (s : ℝ) :
    (ideals (∅ : Finset ↥bad) C s).card =
      Nat.card {I : I₀ // (Ideal.absNorm I.val:ℝ) ≤ s ∧ ClassGroup.mk0 I=C} := by
  have h : (↑(ideals (∅ : Finset ↥bad) C s) : Set I₀) =
      {I : I₀ | (Ideal.absNorm I.val:ℝ) ≤ s ∧ ClassGroup.mk0 I=C} := by
    ext I
    simp [member,clean,nrm]
  rw [←Set.ncard_coe_finset]
  exact (congrArg Set.ncard h).trans (Nat.card_coe_set_eq _).symm

#print axioms nrm_prime
#print axioms member
#print axioms empty_count

end
end Proofs.Beal.VariableOrbitClassCount
