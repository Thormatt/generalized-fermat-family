module

public import Proofs.Beal.VariableOrbitBridgeEntry
public import Proofs.Beal.VariableOrbitBernoulliRows
import Mathlib.Tactic

/-! # One common scale for every entry of an odd Sylvester matrix -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgePolynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open VariableOrbitBridgeEntry (Small height)
open VariableOrbitBernoulliRows (form oddPart)
open VariableOrbitBernoulliRational (entry)

variable {p n c D : ℕ} {g : (ZMod p)ˣ}

theorem degree (g : (ZMod p)ˣ) (n : ℕ) :
    (oddPart p).natDegree + (form g n).natDegree ≤ 2*p := by
  have f : (form g n).natDegree ≤ p := by
    unfold form
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := mem_range.mp hi
    exact (natDegree_C_mul_X_pow_le ..).trans (by omega)
  have o : (oddPart p).natDegree=(p-1)/2 := by
    rw [oddPart,←C_1,natDegree_X_pow_add_C]
  omega

private theorem small_zero : Small p c D 0 := ⟨0,by simp,by simp⟩

private theorem odd (large : 2 < p) (low : D ≤ p^c) (j : ℕ) :
    Small p c D ((oddPart p).coeff j) := by
  have one : Small p c D 1 := ⟨D,by simp,by simpa using low⟩
  rw [oddPart,coeff_add,coeff_X_pow,coeff_one]
  split <;> split
  · omega
  · simpa using one
  · simpa using one
  · simpa using (small_zero (p:=p) (c:=c) (D:=D))

private theorem column [NeZero p] (h : ∀ a : ℕ, a ≤ p → Small p c D (entry p n a))
    (j : ℕ) : Small p c D ((form g n).coeff j) := by
  rw [form,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq, mem_range]
  split
  · exact h _ (ZMod.val_lt _).le
  · exact small_zero

theorem matrix (n : ℕ) : ∃ c : ℕ, ∀ (p : ℕ) [NeZero p], 2 < p →
    ∃ D : ℕ, 0 < D ∧ ∀ (g : (ZMod p)ˣ) (r s : ℕ) (i j : Fin (r+s)),
    Small p c D (sylvester (oddPart p) (form g n) r s i j) := by
  obtain ⟨a,h⟩ := height n
  refine ⟨a,fun p _ large => ?_⟩
  obtain ⟨d,pos,low,scale⟩ := h p (by omega)
  refine ⟨d,pos,fun g r s i j => ?_⟩
  induction j using Fin.addCases
  · simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · exact column scale _
    · exact small_zero
  · simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · exact odd large low _
    · exact small_zero

#print axioms degree
#print axioms matrix

end
end Proofs.Beal.VariableOrbitBridgePolynomial
