module

public import Proofs.Beal.VariableOrbitCMSelection
public import Proofs.Beal.VariableOrbitParity
import Mathlib.Tactic

/-! # Conductors and lifts in the odd character selection -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMOddConductor
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open NumberField
open Finset DirichletCharacter
open VariableAwayFields (Range residue residue_spec residue_square)
open VariableOrbitZeta (Character primitiveL)
open VariableOrbitCMSelection (selected)
open VariableOrbitParity (primitiveBernoulli oddChars)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Range p q)

theorem signs (χ : Character (p*q)) :
    χ ∈ selected h ↔ χ (residue h) = -1 ∧ χ (-1) = -1 := by
  have mul : χ (-residue h) = χ (-1) * χ (residue h) := by
    rw [← map_mul,neg_one_mul]
  rw [VariableOrbitCMSelection.mem,mul]
  constructor
  · rintro ⟨e,o⟩
    rw [o,neg_one_mul] at e
    exact ⟨neg_eq_iff_eq_neg.mp e,o⟩
  · rintro ⟨e,o⟩
    exact ⟨by rw [o,e]; norm_num,o⟩

theorem at_residue {m : ℕ} (dv : m ∣ p*q) (χ : Character m) :
    changeLevel dv χ (residue h) = χ ((residue h).val : ZMod m) := by
  change changeLevel dv χ ((VariableAwayFields.exponent h):ZMod (p*q)) = _
  rw [changeLevel_eq_cast_of_dvd,ZMod.cast_eq_val]
  rfl

theorem cases_of_mem {χ : Character (p*q)} (sel : χ ∈ selected h) :
    χ.conductor = p ∨ χ.conductor = p*q := by
  have hn : ¬χ.conductor ∣ q := by
    intro dv
    obtain ⟨_,ψ,eq⟩ :=
      (mem_conductorSet_iff_conductor_dvd χ (dvd_mul_left q p)).mpr dv
    have neg := ((signs h χ).mp sel).1
    rw [eq,at_residue,(residue_spec h).2,map_one] at neg
    norm_num at neg
  have dv := χ.conductor_dvd_level
  have pm : p ∣ χ.conductor := by
    by_contra no
    exact hn ((hp.out.coprime_iff_not_dvd.mpr no).symm.dvd_mul_left.mp dv)
  obtain ⟨t,ht⟩ := pm
  rw [ht] at dv ⊢
  rcases (Nat.dvd_prime hq.out).mp (Nat.dvd_of_mul_dvd_mul_left hp.out.pos dv) with rfl|rfl
  · exact Or.inl (mul_one p)
  · exact Or.inr rfl

theorem induced (ψ : Character p) :
    changeLevel (dvd_mul_right p q) ψ ∈ selected h ↔ ψ ∈ oddChars p := by
  have sign : changeLevel (dvd_mul_right p q) ψ (-1) = ψ (-1) := by
    simpa only [Int.cast_neg,Int.cast_one] using
      changeLevel_eq_cast_of_dvd' ψ (dvd_mul_right p q) (a:=(-1:ℤ)) ⟨-1,0,by norm_num⟩
  rw [signs,at_residue,(residue_spec h).1,sign,oddChars,mem_filter]
  simp only [mem_univ,true_and,and_self]
  rfl

theorem lifted :
    (selected h).filter (fun χ => χ.conductor = p) =
      (oddChars p).image (changeLevel (R:=ℂ) (dvd_mul_right p q)) := by
  ext χ
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨sel,cond⟩
    obtain ⟨_,ψ,eq⟩ :=
      (mem_conductorSet_iff_conductor_dvd χ (dvd_mul_right p q)).mpr (dvd_of_eq cond)
    exact ⟨ψ,(induced h ψ).mp (eq ▸ sel),eq.symm⟩
  · rintro ⟨ψ,mem,rfl⟩
    have sel := (induced h ψ).mpr mem
    refine ⟨sel,(cases_of_mem h sel).resolve_right ?_⟩
    rw [conductor_changeLevel]
    intro eq
    have dv := ψ.conductor_dvd_level
    rw [eq] at dv
    rw [← mul_one p] at dv
    exact hq.out.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp.out.pos (by simpa using dv))

#print axioms cases_of_mem
#print axioms lifted

end
end Proofs.Beal.VariableOrbitCMOddConductor
