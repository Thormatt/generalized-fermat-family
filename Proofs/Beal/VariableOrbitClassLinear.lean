module

public import Proofs.Beal.VariableOrbitClassDensity
import Mathlib.Tactic

/-! # A uniform linear bound for counts of ideals with bounded norm -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassLinear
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

theorem limit (K : Type*) [Field K] [NumberField K] :
    ∃ A : ℝ, Tendsto (fun s : ℝ => ((bounded K s).card:ℝ)/s) atTop (𝓝 A) := by
  refine ⟨_,(NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).congr ?_⟩
  intro s
  have e : (↑(bounded K s) : Set (Ideal (𝓞 K))⁰) =
      {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm I.val:ℝ) ≤ s} := by
    ext I
    simp [mem_bounded,nrm]
  have h := (congrArg Set.ncard e).trans (Nat.card_coe_set_eq _).symm
  rw [Set.ncard_coe_finset] at h
  rw [h]
  rfl

theorem bound (K : Type*) [Field K] [NumberField K] :
    ∃ M : ℝ, 0<M ∧ ∀ s : ℝ, 0<s → ((bounded K s).card:ℝ) ≤ M*s := by
  obtain ⟨A,tend⟩ := limit K
  obtain ⟨B,hB⟩ := eventually_atTop.1 (tend.eventually (gt_mem_nhds (lt_add_one A)))
  let M := max (A+1) ((bounded K B).card+1:ℝ)
  have large : ((bounded K B).card:ℝ) < M := (lt_add_one _).trans_le (le_max_right _ _)
  have pos : 0<M := lt_of_le_of_lt (Nat.cast_nonneg _) large
  refine ⟨M,pos,fun s hs => ?_⟩
  by_cases hi : B≤s
  · have e : ((bounded K s).card:ℝ)/s < A+1 := hB s hi
    exact (div_le_iff₀ hs).mp (e.le.trans (le_max_left _ _))
  by_cases one : 1≤s
  · have sub : bounded K s ⊆ bounded K B :=
      fun I h => mem_bounded.mpr ((mem_bounded.mp h).trans (le_of_not_ge hi))
    have e := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
    exact (e.trans large.le).trans (le_mul_of_one_le_right pos.le one)
  have e : bounded K s=∅ := eq_empty_iff_forall_notMem.mpr (fun I h =>
    one ((nrm_ge _).trans (mem_bounded.mp h)))
  rw [e,card_empty,Nat.cast_zero]
  exact (mul_pos pos hs).le

#print axioms limit
#print axioms bound

end
end Proofs.Beal.VariableOrbitClassLinear
