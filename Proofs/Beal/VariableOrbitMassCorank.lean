module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! # A rank defect in characteristic q forces a power of q in an integral determinant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassCorank
noncomputable section

open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K]

private theorem rank_step (A : Matrix ι ι K) (i : ι) (v : ι → K) :
    (A.updateRow i v).rank ≤ A.rank + 1 := by
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row]
  have incl : Set.range (A.updateRow i v).row ⊆ Set.range A.row ∪ {v} := by
    rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j
      exact Or.inr (show (A.updateRow i v).row i = v by rw [row_apply',updateRow_self])
    exact Or.inl ⟨j,by rw [row_apply',row_apply',updateRow_ne h]⟩
  refine (Submodule.finrank_mono (Submodule.span_mono (R:=K) incl)).trans ?_
  rw [Submodule.span_union]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left ((finrank_span_le_card {v}).trans (by simp)) _)

variable [CharP K q]

/-- Project a nonzero dependence over the extension field to the prime field
with one coefficient exactly one, then lift its coefficients to integers. -/
private theorem pivot (A : Matrix ι ι ℤ)
    (low : ((Int.castRingHom K).mapMatrix A).rank < Fintype.card ι) :
    ∃ (i : ι) (w : ι → ℤ), w i = 1 ∧ ∀ j, (q:ℤ) ∣ ∑ u, w u * A u j := by
  let _ := ZMod.algebra K q
  have dep : ¬LinearIndependent K ((Int.castRingHom K).mapMatrix A).row :=
    fun h => low.ne h.rank_matrix
  obtain ⟨c,rel,i,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod q) nz
  let w : ι → ℤ := fun u => ((φ (c u)).val : ℤ)
  refine ⟨i,w,?_,?_⟩
  · let _ : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
    simp only [w,hφ,ZMod.val_one,Int.natCast_one]
  intro j
  have eq := congrFun rel j
  simp only [Finset.sum_apply,Pi.smul_apply,row_apply,Pi.zero_apply,smul_eq_mul,
    RingHom.mapMatrix_apply,map_apply,Int.coe_castRingHom] at eq
  have rel' : ∑ u, A u j • c u = 0 := by
    simpa only [zsmul_eq_mul,mul_comm] using eq
  have val := congrArg φ rel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [map_sum,map_zsmul,map_zero] at val
  simpa only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,w,
    Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm] using val

/-- This works over every residue extension, without any degree assumption on it. -/
theorem dvd (A : Matrix ι ι ℤ) {d : ℕ}
    (drop : d + ((Int.castRingHom K).mapMatrix A).rank ≤ Fintype.card ι) :
    (q:ℤ)^d ∣ A.det := by
  induction d generalizing A with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ d ih =>
    obtain ⟨i,w,unit,h⟩ := pivot (q:=q) (K:=K) A (by omega)
    choose v hv using h
    have comb : ∑ u, w u • A u = (q:ℤ) • v := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact hv j
    have det := A.det_updateRow_sum i w
    rw [comb,det_updateRow_smul,unit,one_smul] at det
    have rank : ((Int.castRingHom K).mapMatrix (A.updateRow i v)).rank ≤
        ((Int.castRingHom K).mapMatrix A).rank + 1 := by
      rw [RingHom.mapMatrix_apply,Matrix.map_updateRow]
      exact rank_step _ _ _
    rw [←det,pow_succ']
    exact mul_dvd_mul_left _ (ih _ (by omega))

#print axioms dvd

end
end Proofs.Beal.VariableOrbitMassCorank
