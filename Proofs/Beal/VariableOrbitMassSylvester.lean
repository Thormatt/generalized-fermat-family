module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # Distinct common roots give independent relations on the rows of a Sylvester matrix -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassSylvester
noncomputable section
open Polynomial Matrix
variable {K : Type*} [Field K] {m n d : ℕ}

/-- A column of the Sylvester matrix is a shifted polynomial with zero padding. -/
private theorem column {f : K[X]} (hf : f.natDegree ≤ n) (j N : ℕ) (room : j+n < N)
    {x : K} (hx : f.eval x = 0) :
    (∑ i : Fin N, x^i.val * (if i.val ∈ Set.Icc j (j+n) then f.coeff (i.val-j) else 0)) = 0 := by
  have deg : (f*X^j).natDegree < N := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    omega
  have eq : (f*X^j).eval x = 0 := by rw [eval_mul,hx,zero_mul]
  rw [eval_eq_sum_range' deg,← Fin.sum_univ_eq_sum_range] at eq
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro i _
  rw [mul_comm,coeff_mul_X_pow']
  simp only [Set.mem_Icc,ite_and]
  split_ifs with h₁ h₂ <;> try rfl
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i.val-j by omega)]

/-- The size parameters are upper bounds, allowing either degree to drop upon reduction. -/
theorem drop {f g : K[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (v : Fin d → K) (inj : Function.Injective v) (size : d ≤ m+n)
    (zf : ∀ i, f.eval (v i) = 0) (zg : ∀ i, g.eval (v i) = 0) :
    d + (sylvester f g m n).rank ≤ m+n := by
  let V : Matrix (Fin d) (Fin (m+n)) K := Matrix.of fun i j => v i ^ j.val
  have rel : V * sylvester f g m n = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    induction j using Fin.addCases with
    | left j =>
      simp only [V,sylvester,Matrix.of_apply,Fin.addCases_left]
      exact column hg j.val (m+n) (by omega) (zg i)
    | right j =>
      simp only [V,sylvester,Matrix.of_apply,Fin.addCases_right]
      exact column hf j.val (m+n) (by omega) (zf i)
  have indep : LinearIndependent K V.row := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have zero : c = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero inj ?_
      intro j
      have h := congrFun hc (Fin.castLE size j)
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row_apply,V,Matrix.of_apply,
        Fin.val_castLE,Pi.zero_apply] using h
    exact congrFun zero i
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero rel
  rwa [indep.rank_matrix,Fintype.card_fin,Fintype.card_fin] at h

#print axioms drop

end
end Proofs.Beal.VariableOrbitMassSylvester
