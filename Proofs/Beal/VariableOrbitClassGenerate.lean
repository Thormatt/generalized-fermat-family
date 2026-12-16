module

public import Proofs.Beal.VariableOrbitClassAvoid
public import Proofs.Beal.VariableOrbitClassExceptional
import Mathlib.Tactic

/-! # Degree-one primes outside any finite rational list generate the class group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassGenerate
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
open VariableOrbitClassCount
variable {bad : Set (HeightOneSpectrum (𝓞 K))}

def generators (bad : Set (HeightOneSpectrum (𝓞 K))) : Set (ClassGroup (𝓞 K)) :=
  {C | ∃ P : X, P ∉ bad ∧ ClassGroup.mk0 (prime P)=C}

theorem factors (I : I₀) (avoids : ∀ P : ↥bad, ¬prime P.val ∣ I) :
    ClassGroup.mk0 I ∈ Subgroup.closure (generators bad) := by
  induction I using WellFounded.induction
      (measure (fun J : I₀ => Ideal.absNorm J.val)).wf with
  | h I ih =>
    by_cases hI : I.val=⊤
    · have one : I=1 := Subtype.ext (hI.trans Ideal.one_eq_top.symm)
      rw [one,map_one]
      exact Subgroup.one_mem _
    obtain ⟨P,max,le⟩ := Ideal.exists_le_maximal _ hI
    have nz : P≠⊥ := fun e => nonZeroDivisors.ne_zero I.property
      (bot_unique (le.trans e.le))
    let v : X := ⟨P,max.isPrime,nz⟩
    have hd : prime v ∣ I := nonZeroDivisors_dvd_iff_dvd_coe.mpr (Ideal.dvd_iff_le.mpr le)
    have out : v∉bad := fun h => avoids ⟨v,h⟩ hd
    obtain ⟨J,eq⟩ := hd
    have small : Ideal.absNorm J.val < Ideal.absNorm I.val := by
      have lt : nrm J<nrm I := by
        rw [eq,nrm_mul]
        exact lt_mul_of_one_lt_left (nrm_pos J) (nrm_prime v)
      exact Nat.cast_lt (α:=ℝ) |>.mp lt
    have keep : ∀ Q : ↥bad, ¬ prime Q.val ∣ J :=
      fun Q d => avoids Q (d.trans ⟨prime v,eq.trans (mul_comm _ _)⟩)
    rw [eq,map_mul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨v,out,rfl⟩) (ih J small keep)

theorem generate (summ : Summable (VariableOrbitClassDensity.factor (bad:=bad))) :
    Subgroup.closure (generators bad)=⊤ := by
  apply top_unique
  intro C _
  obtain ⟨I,rfl,avoid⟩ := VariableOrbitClassAvoid.exists_ideal summ C
  exact factors I avoid

theorem degree_one (K : Type*) [Field K] [NumberField K] (S : Finset ℕ) :
    Subgroup.closure (generators (K:=K)
      {P | ¬ ((Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal ∉ S)})=⊤ := by
  apply generate
  apply VariableOrbitClassExceptional.summable_of_finite K S
  exact fun _ h pr => of_not_not (fun ne => h ⟨pr,ne⟩)

theorem test {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (φ : Cl →* G)
    (h : ∀ P : X, (Ideal.absNorm P.asIdeal).Prime ∧ Ideal.absNorm P.asIdeal≠p →
      φ (ClassGroup.mk0 (prime P))=1) (C : Cl) : φ C=1 := by
  have le : Subgroup.closure (generators (VariableOrbitClassExceptional.bad K p)) ≤ φ.ker := by
    rw [Subgroup.closure_le]
    rintro x ⟨P,out,rfl⟩
    exact h P (of_not_not out)
  rw [generate (VariableOrbitClassExceptional.summable K p)] at le
  exact le (Subgroup.mem_top C)

#print axioms generate
#print axioms degree_one
#print axioms test

end
end Proofs.Beal.VariableOrbitClassGenerate
