module

public import Proofs.Beal.VariableOrbitTwinSevenLift
public import Proofs.Beal.VariableOrbitRoomBulkRank
public import Proofs.Beal.VariableOrbitLineCorank
import Mathlib.Tactic

/-! # The signed class count at conductor 7 · 113

Counting residual characters over a splitting field bounds the corank.
In the one-dimensional case the single lifted value rules out a second
factor of 113 in the determinant.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenRank
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 8000

open NumberField Finset
open scoped Classical VariableOrbitTwinSevenRow
open VariableAwayFields (Range)
open VariableOrbitRoomSplitField (O)
open VariableOrbitRoomSplitProduct (eig)
open VariableOrbitRoomSafeSplit (residue singular)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMRefine (dimension)
open VariableOrbitCMDeterminant (delta)
open VariableOrbitRankAudit (count)

local notation "N" => (7*113:ℕ)
local notation "U" => (ZMod N)ˣ
local notation "R" => O 113 N
local notation "D" => DirichletCharacter R N

theorem cop : (7:ZMod 113) ≠ 1 := by decide +kernel

variable (h : Range 7 113)

include h in
theorem good : ¬ 113 ∣ Nat.totient N := by
  rw [←ZMod.card_units_eq_totient]
  exact VariableOrbitCMRational.tame h cop

theorem at_most_one : #{χ : D | (113:R) ∣ eig (kernel h) χ} ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro χ hχ ψ hψ
  have a := (singular χ _).mp (mem_filter.mp hχ).2
  have b := (singular ψ _).mp (mem_filter.mp hψ).2
  apply VariableOrbitRoomRationalLift.unique (good h)
  intro u
  exact (VariableOrbitTwinSevenUnique.formula h (residue χ) a u).trans
    (VariableOrbitTwinSevenUnique.formula h (residue ψ) b u).symm

private theorem step (a b c : ℕ) (e : a+b=c) (le : a ≤ 1) : b=c ∨ b+1=c := by omega

theorem corank : dimension 113 (kernel h) = Fintype.card U ∨
    dimension 113 (kernel h) + 1 = Fintype.card U := by
  have e := VariableOrbitRoomBulkRank.dimension_add (good h) (kernel h)
  exact step _ _ _ e (at_most_one h)

theorem determinant : ¬113^2 ∣ (delta h).natAbs := by
  apply (VariableOrbitCMRational.criterion h cop).mpr
  rcases corank h with full|line
  · exact Or.inl full
  obtain ⟨χ,hχ,_⟩ := VariableOrbitCMRefine.character _ line
  exact Or.inr ⟨line,χ,hχ,VariableOrbitTwinSevenLift.nonzero h χ hχ⟩

theorem test : VariableOrbitLineCorank.Test h :=
  (VariableOrbitLineCorank.criterion h cop).mp (determinant h)

theorem rank (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {7*113} ℚ E]
    (h : Range 7 113) : count E h ≤ 113 :=
  VariableOrbitLineCorank.bound h E (determinant h)

#print axioms at_most_one
#print axioms corank
#print axioms determinant
#print axioms test
#print axioms rank

end
end Proofs.Beal.VariableOrbitTwinSevenRank
