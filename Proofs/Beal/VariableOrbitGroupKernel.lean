module

public import Proofs.Beal.VariableOrbitGroupPolynomial
import Mathlib.Tactic

/-! # The exact polynomial relation of a group monomial -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGroupKernel
open Polynomial Finset VariableOrbitGroupPolynomial
noncomputable section

variable {R G : Type*} [CommRing R] [CommMonoid G] {n : ℕ} {g : G}

theorem relation (hg : orderOf g=n) : ev g (X^n-1 : R[X])=0 := by
  rw [map_sub,map_pow,map_one,ev_X,←map_pow,←hg,pow_orderOf_eq_one,map_one,sub_self]

theorem read (hg : orderOf g=n) {F : R[X]} (deg : F.natDegree < n)
    {i : ℕ} (hi : i < n) : (ev g F).coeff (g^i)=F.coeff i := by
  classical
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' deg,map_sum]
  simp only [ev_term,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [MonoidAlgebra.coeff_single]
  intro j hj ne
  have h : g^j ≠ g^i := fun e => ne (powers hg hj (mem_range.mpr hi) e)
  simp [MonoidAlgebra.coeff_single,h]

theorem short (hg : orderOf g=n) {F : R[X]} (deg : F.natDegree < n) (h : ev g F=0) :
    F=0 := by
  ext i
  by_cases hi : i < n
  · rw [←read hg deg hi,h]
    simp
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_zero]

theorem kernel [Nontrivial R] (hg : orderOf g=n) (pos : 0 < n) (F : R[X]) :
    ev g F=0 ↔ X^n-1 ∣ F := by
  constructor
  · intro h
    have monic : (X^n-1 : R[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1:R) pos.ne'
    have degree : (X^n-1 : R[X]).natDegree=n := by
      simpa only [C_1] using natDegree_X_pow_sub_C (n:=n) (1:R)
    have ne : (X^n-1 : R[X]) ≠ 1 := by
      intro e
      rw [e,natDegree_one] at degree
      exact pos.ne degree
    rw [←modByMonic_eq_zero_iff_dvd monic]
    apply short hg
    · exact (natDegree_modByMonic_lt F monic ne).trans_eq degree
    rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,relation hg,zero_mul,h,sub_self]
  rintro ⟨a,rfl⟩
  rw [map_mul,relation hg,zero_mul]

#print axioms read
#print axioms kernel
end
end Proofs.Beal.VariableOrbitGroupKernel
