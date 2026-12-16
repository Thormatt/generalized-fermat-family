module

public import Proofs.Beal.VariableOrbitClassCount
import Mathlib.Tactic

/-! # Dividing a prime out of a fixed class in a finite sieve -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassRemove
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

theorem no_dvd {P Q : ↥bad} (ne : Q≠P) : ¬prime Q.val ∣ prime P.val := by
  intro h
  have d : Q.val.asIdeal ∣ P.val.asIdeal := nonZeroDivisors_dvd_iff_dvd_coe.mp h
  exact ne (Subtype.ext (HeightOneSpectrum.ext
    (P.val.isMaximal.eq_of_le Q.val.isPrime.ne_top (Ideal.le_of_dvd d)).symm))

theorem clean_mul {S : Finset ↥bad} {P : ↥bad} (hp : P∉S) (J : I₀) :
    clean S (prime P.val*J) ↔ clean S J := by
  refine ⟨fun h Q hQ dv => h Q hQ (dvd_mul_of_dvd_right dv _),?_⟩
  intro h Q hQ dv
  have d : Q.val.asIdeal ∣ P.val.asIdeal * J.val := nonZeroDivisors_dvd_iff_dvd_coe.mp dv
  rcases Q.val.prime.dvd_or_dvd d with e|e
  · exact no_dvd (P:=P) (Q:=Q) (fun eq => hp (eq ▸ hQ))
      (nonZeroDivisors_dvd_iff_dvd_coe.mpr e)
  exact h Q hQ (nonZeroDivisors_dvd_iff_dvd_coe.mpr e)

theorem remove {S : Finset ↥bad} {P : ↥bad} (hp : P∉S) (C : Cl) (s : ℝ) :
    ((ideals S C s).filter fun I => prime P.val ∣ I).card =
      (ideals S ((ClassGroup.mk0 (prime P.val))⁻¹*C) (s/nrm (prime P.val))).card := by
  let A := prime P.val
  have m (J : I₀) :
      A*J ∈ ideals S C s ↔ J ∈ ideals S ((ClassGroup.mk0 A)⁻¹*C) (s/nrm A) := by
    rw [member,member,nrm_mul,map_mul,le_div_iff₀ (nrm_pos A),mul_comm (nrm J),
      eq_inv_mul_iff_mul_eq,clean_mul hp]
  symm
  refine card_bij (fun J _ => A*J) (fun J h => mem_filter.mpr ⟨(m J).mpr h,dvd_mul_right _ _⟩)
    (fun _ _ _ _ he => mul_left_cancel he) ?_
  intro I h
  obtain ⟨hI,J,rfl⟩ := mem_filter.mp h
  exact ⟨J,(m J).mp hI,rfl⟩

theorem recurrence {S : Finset ↥bad} {P : ↥bad} (hp : P∉S) (C : Cl) (s : ℝ) :
    (ideals (insert P S) C s).card +
      (ideals S ((ClassGroup.mk0 (prime P.val))⁻¹*C) (s/nrm (prime P.val))).card =
    (ideals S C s).card := by
  have e : ideals (insert P S) C s =
      (ideals S C s).filter fun I => ¬prime P.val ∣ I := by
    ext I
    simp only [member,mem_filter,clean,forall_mem_insert]
    tauto
  rw [e,←remove hp,Nat.add_comm]
  exact card_filter_add_card_filter_not _

#print axioms remove
#print axioms recurrence

end
end Proofs.Beal.VariableOrbitClassRemove
