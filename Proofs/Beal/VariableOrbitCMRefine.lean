module

public import Proofs.Beal.VariableOrbitCMTeich
public import Proofs.Beal.VariableOrbitCMPerturb
import Mathlib.Tactic

/-! # Resolve the determinant obstruction using the rank and at most one lifted value -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMRefine
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Matrix
open VariableOrbitCMGroupDet (conv)
open VariableOrbitCMLine (zero)
open VariableOrbitCMTeich (lift)
open VariableOrbitCMLift (value)
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {N q : ℕ} [NeZero N] [hq : Fact q.Prime]
local notation "U" => (ZMod N)ˣ

def dimension (q : ℕ) [Fact q.Prime] (t : U → ℤ) :=
  ((Int.castRingHom (ZMod q)).mapMatrix (conv t)).rank

def Simple (q : ℕ) [Fact q.Prime] (t : U → ℤ) : Prop :=
  dimension q t + 1 = Fintype.card U ∧
  ∃ χ : U →* (ZMod q)ˣ, zero t χ ∧ value t ((lift q).comp χ) ≠ 0

variable (t : (ZMod N)ˣ → ℤ)

theorem full : dimension q t = Fintype.card U ↔ ¬(q:ℤ) ∣ (conv t).det := by
  let A := (Int.castRingHom (ZMod q)).mapMatrix (conv t)
  change A.rank = _ ↔ _
  rw [←mulVec_surjective_iff_rank_eq_card, mulVec_surjective_iff_isUnit,
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [show A.det = ((conv t).det : ZMod q) from (RingHom.map_det _ _).symm,
    ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem character (rank : dimension q t + 1 = Fintype.card U) :
    ∃! χ : U →* (ZMod q)ˣ, zero t χ :=
  VariableOrbitCMLine.unique t rank

theorem criterion (good : ¬q ∣ Fintype.card U) :
    ¬(q:ℤ)^2 ∣ (conv t).det ↔ dimension q t = Fintype.card U ∨ Simple q t := by
  rw [full (q:=q) t]
  constructor
  · intro nd
    by_cases dv : (q:ℤ) ∣ (conv t).det
    · have rank := VariableOrbitCMPerturb.corank (conv t) dv nd
      obtain ⟨χ,hχ,_⟩ := character (q:=q) t rank
      exact Or.inr ⟨rank,χ,hχ,(VariableOrbitCMLift.criterion t _ rank good
        (VariableOrbitCMTeich.zero t χ hχ)).not.mp nd⟩
    exact Or.inl dv
  rintro (nd|⟨rank,χ,hχ,nz⟩)
  · exact fun h => nd (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) h)
  exact (VariableOrbitCMLift.criterion t _ rank good
    (VariableOrbitCMTeich.zero t χ hχ)).not.mpr nz

/-- A failed square test is either a multiple loss or one bad lifted value. -/
theorem failure (good : ¬q ∣ Fintype.card U) :
    (q:ℤ)^2 ∣ (conv t).det ↔
      dimension q t + 2 ≤ Fintype.card U ∨
      (dimension q t + 1 = Fintype.card U ∧
       ∃ χ : U →* (ZMod q)ˣ, zero t χ ∧ value t ((lift q).comp χ) = 0) := by
  have bound : dimension q t ≤ Fintype.card U := Matrix.rank_le_card_width _
  constructor
  · intro hd
    have small := mt (criterion t good).mpr (not_not.mpr hd)
    have ne := (not_or.mp small).1
    by_cases rank : dimension q t + 1 = Fintype.card U
    · obtain ⟨χ,hχ,_⟩ := character t rank
      exact Or.inr ⟨rank,χ,hχ,(VariableOrbitCMLift.criterion t _ rank good
        (VariableOrbitCMTeich.zero t χ hχ)).mp hd⟩
    exact Or.inl (by omega)
  rintro (drop|⟨rank,χ,hχ,eq⟩)
  · by_contra bad
    rcases (criterion t good).mp bad with full|⟨rank,_⟩ <;> omega
  exact (VariableOrbitCMLift.criterion t _ rank good
    (VariableOrbitCMTeich.zero t χ hχ)).mpr eq

#print axioms full
#print axioms character
#print axioms criterion
#print axioms failure

end
end Proofs.Beal.VariableOrbitCMRefine
