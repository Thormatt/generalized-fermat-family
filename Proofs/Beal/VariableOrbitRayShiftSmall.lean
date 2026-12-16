module

public import Proofs.Beal.VariableOrbitRayShiftFold
import Mathlib.Tactic

/-! # Visibility below p and two selected Fourier coefficients

When q < p the axis coefficient at 1 cannot equal the one at 0.
For the infinity branches, the denominator-cleared binomial has
an isolated odd coefficient at either 1 or 3, except at (5,3).
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftSmall
open Finset VariableWitt VariableCusp VariableSplitWitt
open VariableOrbitRayShiftOrbit VariableOrbitRayShiftFold
open VariableOrbitRayShiftFourier VariableOrbitRayShiftBinomial
set_option maxHeartbeats 1200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

omit hp in
theorem not_flat (below : q<p) : ¬flat p q := by
  intro e
  have z : reduced p q 0=0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [Nat.mod_eq_of_lt (b.trans below),ite_eq_right (by omega)]
  have one : reduced p q 1 = entry q 1 := by
    rw [reduced,sum_eq_single_of_mem 1 (mem_Ico.mpr ⟨le_rfl,hq.out.one_lt⟩)]
    · rw [Nat.mod_eq_of_lt (hq.out.one_lt.trans below),ite_eq_left rfl]
    · intro i hi ne
      rw [Nat.mod_eq_of_lt ((mem_Ico.mp hi).2.trans below),ite_eq_right ne]
  have eq := (reduce 1 0).mp (e 1 (hq.out.one_lt.trans below))
  rw [one,z,Nat.modEq_zero_iff_dvd] at eq
  exact entry_nonzero (mem_Ico.mpr ⟨le_rfl,hq.out.one_lt⟩) eq

variable {K : Type*} [Field K] [Finite K] [CharP K q] {w : K}

theorem axis (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (full : Full p q) (below : q<p) : Shift h .axis odd hw := by
  by_contra no
  exact not_flat below ((exact_test h odd hw full).mp no)

omit [Finite K] [CharP K q] hp hq in
theorem low (K : Type*) [Field K] (below : q<p) {j : ℕ} (hj : j ∈ Ico 1 q)
    (oj : Odd j) :
    coeff (Ico 1 q) (fun i => (entry q i:K)*((-1:K)^i-1)) id p j =
      (entry q j:K)*(-2) := by
  rw [coeff,sum_eq_single_of_mem j hj]
  · rw [id_eq,Nat.mod_eq_of_lt ((mem_Ico.mp hj).2.trans below),ite_eq_left rfl,
      oj.neg_pow,one_pow]
    ring
  · intro i hi ne
    rw [id_eq,Nat.mod_eq_of_lt ((mem_Ico.mp hi).2.trans below),ite_eq_right ne]

omit [Finite K] [CharP K q] hp hq in
theorem high (K : Type*) [Field K] (below : q<p) (op : Odd p) (oq : Odd q)
    {j : ℕ} (hj : j<q) (oj : Odd j) :
    coeff (Ico 1 q) (fun i => (entry q i:K)*((-1:K)^i+1)) (fun i => i+q) p j = 0 := by
  apply sum_eq_zero
  intro i hi
  split
  next e =>
    dsimp only at e ⊢
    have lt := (mem_Ico.mp hi).2
    have ij : i+q=p+j := by
      by_cases a : i+q<p
      · rw [Nat.mod_eq_of_lt a] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+q),Nat.mod_eq_of_lt (by omega)] at e
        omega
    have oi : Odd i := by
      rw [Nat.odd_iff] at op oq oj ⊢
      omega
    rw [oi.neg_pow,one_pow,neg_add_cancel,mul_zero]
  next => rfl

omit hp in
theorem index (odd : Odd q) (below : q<p) (good : ¬(p=5 ∧ q=3)) :
    ∃ j ∈ Ico 1 q, Odd j ∧ 2*q%p ≠ j := by
  by_cases e : 2*q%p=1
  · have gt : 3<q := by
      have := hq.out.two_le
      rw [Nat.odd_iff] at odd
      by_contra! le
      have q3 : q=3 := by omega
      rw [q3] at e
      have bound : p≤6 := by
        by_contra! lt
        rw [Nat.mod_eq_of_lt (by omega)] at e
        omega
      interval_cases p <;> simp_all
    exact ⟨3,mem_Ico.mpr ⟨by decide,gt⟩,by decide,by omega⟩
  · exact ⟨1,mem_Ico.mpr ⟨le_rfl,hq.out.one_lt⟩,by decide,e⟩

#print axioms axis
#print axioms high
#print axioms index
end Proofs.Beal.VariableOrbitRayShiftSmall
