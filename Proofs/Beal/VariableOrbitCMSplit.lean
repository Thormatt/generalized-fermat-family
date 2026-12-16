module

public import Proofs.Beal.VariableOrbitCMSecondKernel
public import Proofs.Beal.VariableOrbitCMFiltered
import Mathlib.Tactic

/-! # The relative character product consists of the selected odd factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMSplit
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open Finset
open VariableAwayFields (Range residue exponent)
open VariableOrbitZeta (Character)
open VariableOrbitRankSubfield (F)
open VariableOrbitRankCriterion (D)
open VariableOrbitCMFirstKernel (kerF first)
open VariableOrbitCMSecondKernel (kerD second)
open VariableOrbitCMSelection (selected)
open VariableOrbitCMFourier (characters)
open scoped Classical

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
variable [IsGalois ℚ (F E h)] [IsGalois ℚ (D E h)]

omit [IsGalois ℚ (D E h)] in
theorem first_mem (χ : Character (p*q)) :
    χ ∈ characters (kerF E h) ↔ χ (-residue h) = 1 := by
  rw [first, VariableOrbitCMFiltered.criterion, Subgroup.zpowers_le, MonoidHom.mem_ker]
  exact Units.ext_iff

theorem second_mem (χ : Character (p*q)) :
    χ ∈ characters (kerD E h) ↔ χ (-residue h) = 1 ∧ χ (-1) = 1 := by
  rw [second, VariableOrbitCMFiltered.criterion, sup_le_iff,
    ← VariableOrbitCMFiltered.criterion, first_mem, Subgroup.zpowers_le, MonoidHom.mem_ker]
  exact and_congr_right fun _ => Units.ext_iff

theorem decompose : (characters (kerF E h)).erase 1 =
    (characters (kerD E h)).erase 1 ∪ selected h := by
  ext χ
  rw [mem_union,mem_erase,mem_erase,first_mem,second_mem,VariableOrbitCMSelection.mem]
  constructor
  · rintro ⟨nt,ht⟩
    rcases DirichletCharacter.even_or_odd χ with ev | od
    · exact Or.inl ⟨nt,ht,ev⟩
    · exact Or.inr ⟨ht,od⟩
  · rintro (⟨nt,ht,_⟩ | ⟨ht,od⟩)
    · exact ⟨nt,ht⟩
    · refine ⟨?_,ht⟩
      rintro rfl
      exact DirichletCharacter.not_even_and_odd _ ⟨DirichletCharacter.even_one,od⟩

theorem separate : Disjoint ((characters (kerD E h)).erase 1) (selected h) := by
  refine disjoint_left.mpr ?_
  intro χ hd hs
  exact DirichletCharacter.not_even_and_odd χ
    ⟨((second_mem E h χ).mp (mem_erase.mp hd).2).2, ((VariableOrbitCMSelection.mem h χ).mp hs).2⟩

theorem product {A : Type*} [CommMonoid A] (f : Character (p*q) → A) :
    (∏ χ ∈ (characters (kerF E h)).erase 1, f χ) =
      (∏ χ ∈ (characters (kerD E h)).erase 1, f χ) * ∏ χ ∈ selected h, f χ := by
  rw [decompose,prod_union (separate E h)]

#print axioms decompose
#print axioms separate
#print axioms product

end
end Proofs.Beal.VariableOrbitCMSplit
