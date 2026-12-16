module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Multiples of large square divisors in an initial interval -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassSquares
noncomputable section

open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {X N : ℕ}

theorem multiples (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (#{n ∈ Icc 1 X | d ∣ n} : ℝ) ≤ (X:ℝ)/d := by
  have h : #{n ∈ Icc 1 X | d ∣ n} ≤ X/d := by
    rw [←Nat.card_multiples']
    apply card_le_card
    intro n hn
    obtain ⟨i,dv⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp i
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,dv⟩
  apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
  exact_mod_cast (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self X d)

theorem unite (s : Finset ℕ) (B : ℕ → Finset ℕ) {f : ℕ → ℝ}
    (h : ∀ m ∈ s, ((B m).card:ℝ) ≤ f m) :
    ((s.biUnion B).card:ℝ) ≤ ∑ m ∈ s, f m := by
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s:=s) (t:=B))

theorem tail (X : ℕ) (low : 0 < N) :
    (∑ m ∈ Ioc N X, ((m:ℝ)^2)⁻¹) ≤ (N:ℝ)⁻¹ := by
  by_cases le : N ≤ X
  · suffices h : (∑ m ∈ Ioc N X, ((m:ℝ)^2)⁻¹) ≤ (N:ℝ)⁻¹ - (X:ℝ)⁻¹ from
      h.trans (sub_le_self _ (by positivity))
    induction X, le using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have pos : (0:ℝ)<k := by exact_mod_cast low.trans_le hk
      have e : Ioc N (k+1) = insert (k+1) (Ioc N k) := by
        ext m
        simp only [mem_Ioc,mem_insert]
        omega
      rw [e,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
      have est : (((k:ℝ)+1)^2)⁻¹ ≤ (k:ℝ)⁻¹ - ((k:ℝ)+1)⁻¹ := by
        field_simp
        linarith
      linarith
  · rw [Ioc_eq_empty_of_le (le_of_not_ge le),sum_empty]
    positivity

theorem bound (pos : 0 < X) (low : 0 < N) :
    (#{n ∈ Icc 1 X | ∃ m : ℕ, m^2 ∣ n ∧ N<m} : ℝ) ≤ (X:ℝ)/N := by
  let B := fun m : ℕ => {n ∈ Icc 1 X | m^2 ∣ n}
  have sub : {n ∈ Icc 1 X | ∃ m : ℕ, m^2 ∣ n ∧ N<m} ⊆ (Ioc N X).biUnion B := by
    intro n h
    obtain ⟨i,m,dv,gt⟩ := mem_filter.mp h
    have hi := (Nat.le_self_pow (by decide : 2≠0) m).trans
      ((Nat.le_of_dvd (mem_Icc.mp i).1 dv).trans (mem_Icc.mp i).2)
    exact mem_biUnion.mpr ⟨m,mem_Ioc.mpr ⟨gt,hi⟩,mem_filter.mpr ⟨i,dv⟩⟩
  calc
    _ ≤ (((Ioc N X).biUnion B).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ ∑ m ∈ Ioc N X, (X:ℝ)*((m:ℝ)^2)⁻¹ := by
      apply unite
      intro m hm
      have mp := low.trans (mem_Ioc.mp hm).1
      simpa only [B,div_eq_mul_inv,Nat.cast_pow] using multiples X (pow_pos mp 2)
    _ ≤ _ := by
      rw [←mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (tail X low) (by exact_mod_cast pos.le)

#print axioms multiples
#print axioms tail
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassSquares
