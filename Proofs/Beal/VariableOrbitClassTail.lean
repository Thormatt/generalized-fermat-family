module

public import Proofs.Beal.VariableOrbitClassLinear
import Mathlib.Tactic

/-! # Bounding unsieved ideals by their possible exceptional prime divisors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassTail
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

open VariableOrbitClassDensity (factor)

theorem cover (S : Finset ↥bad) (C : Cl) (s : ℝ)
    (h : ∀ I : I₀, ClassGroup.mk0 I=C → ∃ P : ↥bad, prime P.val ∣ I) :
    ∃ T : Finset ↥bad, Disjoint T S ∧
      (ideals S C s).card ≤ ∑ P ∈ T, (bounded K (s/nrm (prime P.val))).card := by
  let D := ideals S C s
  have e (I : ↥D) : ∃ P : ↥bad, prime P.val ∣ I.val := h I.val (member.mp I.property).2.1
  choose v dv using e
  let T := univ.image v
  refine ⟨T,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro P hP mem
    obtain ⟨I,_,rfl⟩ := mem_image.mp hP
    exact (member.mp I.property).2.2 _ mem (dv I)
  let A (P : ↥bad) := (bounded K (s/nrm (prime P.val))).image (fun J => prime P.val*J)
  have sub : D ⊆ T.biUnion A := by
    intro I hI
    let i : ↥D := ⟨I,hI⟩
    refine mem_biUnion.mpr ⟨v i,mem_image_of_mem v (mem_univ i),?_⟩
    obtain ⟨J,hJ⟩ := dv i
    refine mem_image.mpr ⟨J,mem_bounded.mpr ?_,hJ.symm⟩
    have eq : I=prime (v i).val*J := hJ
    have hle := (member.mp hI).1
    rw [eq,nrm_mul,mul_comm] at hle
    exact (le_div_iff₀ (nrm_pos _)).mpr hle
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

theorem bound (S : Finset ↥bad) (C : Cl) {s : ℝ} (hs : 0<s)
    (h : ∀ I : I₀, ClassGroup.mk0 I=C → ∃ P : ↥bad, prime P.val ∣ I)
    {M : ℝ} (hm : ∀ x : ℝ, 0<x → ((bounded K x).card : ℝ) ≤ M*x) :
    ∃ T : Finset ↥bad, Disjoint T S ∧
      ((ideals S C s).card:ℝ)/s ≤ M * ∑ P ∈ T, factor P := by
  obtain ⟨T,d,le⟩ := cover S C s h
  refine ⟨T,d,(div_le_iff₀ hs).mpr ?_⟩
  have ne := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_sum] at ne
  apply ne.trans
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun P _ => (hm _ (div_pos hs (nrm_pos _))).trans_eq ?_
  rw [factor,div_eq_mul_inv]
  ring

#print axioms cover
#print axioms bound

end
end Proofs.Beal.VariableOrbitClassTail
