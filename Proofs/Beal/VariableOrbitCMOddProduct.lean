module

public import Proofs.Beal.VariableOrbitCMOddCard
public import Proofs.Beal.VariableOrbitCMConductors
import Mathlib.Tactic

/-! # The conductor product in the relative discriminant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMOddProduct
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

variable [ho : Fact (Odd q)]
include ho

theorem product :
    (∏ χ ∈ selected h, χ.conductor) = p^((p-1)*(q-1)/4) *
      q^((p-1)*(q-1)/4 - (p-1)/2) := by
  have count := card_filter_add_card_filter_not
    (s:=selected h) (fun χ => χ.conductor=p)
  rw [VariableOrbitCMOddCard.prime,VariableOrbitCMOddCard.card] at count
  have index : (p-1)*(q-1)/4 - (p-1)/2 =
      ((selected h).filter (fun χ => ¬χ.conductor=p)).card := by omega
  rw [index,← VariableOrbitCMOddCard.card h,←prod_const,←prod_const,prod_filter,←prod_mul_distrib]
  refine prod_congr rfl fun χ sel => ?_
  rcases VariableOrbitCMOddConductor.cases_of_mem h sel with a|a
  · simp [a]
  have ne : p*q ≠ p := by
    intro e
    exact hq.out.ne_one (Nat.mul_left_cancel hp.out.pos (e.trans (mul_one p).symm))
  simp [a,ne]

open VariableOrbitRankSubfield (F)
open VariableOrbitRankCriterion (D)

theorem ratio (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E] :
    (discr (F E h)).natAbs = (discr (D E h)).natAbs * ∏ χ ∈ selected h, χ.conductor := by
  rw [VariableOrbitCMConductors.ratio E h,product,mul_assoc]

#print axioms product
#print axioms ratio

end
end Proofs.Beal.VariableOrbitCMOddProduct
