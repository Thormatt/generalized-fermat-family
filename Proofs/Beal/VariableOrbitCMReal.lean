module

public import Proofs.Beal.VariableOrbitCMField
import Mathlib.Tactic

/-! # The real fixed field and the archimedean factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMReal
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D realField)
open scoped VariableOrbitCMField
open NumberField.InfinitePlace

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

theorem identify : (realField E h).toSubfield = maximalRealSubfield (F E h) := by
  ext x
  change x ∈ IntermediateField.fixedField (Subgroup.zpowers (θ₀ E h).toRatAlgEquiv) ↔ _
  rw [IntermediateField.mem_fixedField_iff,Subgroup.forall_mem_zpowers,
    ← IsCMField.complexConj_eq_self_iff, VariableOrbitCMField.theta]
  exact MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy
    (g := (IsCMField.complexConj (F E h)).toRingEquiv.toRatAlgEquiv)

theorem real : IsTotallyReal (D E h) :=
  (isTotallyReal_iff_le_maximalRealSubfield (E := (realField E h).toSubfield)).mpr
    (identify E h).le

attribute [scoped instance] real

theorem regulator : Units.regulator (D E h) = Units.regulator (maximalRealSubfield (F E h)) := by
  exact congrArg (fun U : Subfield (F E h) => Units.regulator U) (identify E h)

private theorem transport {K : Type} [Field K] [NumberField K]
    (S : IntermediateField ℚ K) (U : Subfield K) (eq : S.toSubfield = U) :
    classNumber S = classNumber U := by
  subst U
  rfl

theorem class_number : classNumber (D E h) = classNumber (maximalRealSubfield (F E h)) := by
  exact transport (realField E h) _ (identify E h)

variable [ho : Fact (Odd q)]
include ho

theorem degree : Module.finrank ℚ (D E h) = (p-1)*(q-1)/4 := by
  have hf := Module.finrank_mul_finrank ℚ (D E h) (F E h)
  rw [VariableOrbitRankCriterion.degree, VariableOrbitCMField.degree] at hf
  omega

theorem real_places : nrRealPlaces (D E h) = (p-1)*(q-1)/4 := by
  rw [← IsTotallyReal.finrank,degree]

theorem complex_places : nrComplexPlaces (F E h) = (p-1)*(q-1)/4 := by
  have he := IsTotallyComplex.finrank (F E h)
  rw [VariableOrbitCMField.degree] at he
  omega

theorem rank : Units.rank (F E h) + 1 = (p-1)*(q-1)/4 := by
  have pos := Module.finrank_pos (R:=ℚ) (M:=D E h)
  rw [degree] at pos
  rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero,complex_places]
  omega

#print axioms identify
#print axioms real
#print axioms regulator
#print axioms class_number
#print axioms degree
#print axioms rank

end
end Proofs.Beal.VariableOrbitCMReal
