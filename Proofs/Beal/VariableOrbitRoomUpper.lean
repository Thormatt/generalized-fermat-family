module

public import Proofs.Beal.VariableOrbitJacobiVanishing
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

/-! # The exact binomial carry criterion in the auxiliary prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomUpper
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
variable {ℓ : ℕ} [hl : Fact ℓ.Prime]
local notation "F" => ZMod ℓ

theorem power (i : ℕ) (hi : 0 < i) :
    ∑ x : F, x^i = if ℓ-1 ∣ i then -1 else 0 := by
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have h : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ univ \ {(0:F)}, x^i := by
      rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow hi.ne', add_zero]
    _ = ∑ x : Fˣ, (x:F)^i := by simp [φ, ← h, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units,ZMod.card]

theorem expand (a b : ℕ) :
    (∑ x : F, x^a*(1-x)^b) =
      ∑ i ∈ range (b+1), ((-1:F)^i * b.choose i) * ∑ x : F, x^(a+i) := by
  simp only [sub_eq_add_neg,add_comm (1:F),add_pow,one_pow,mul_one,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [pow_add,neg_eq_neg_one_mul x,mul_pow]
  ring

theorem upper {a b : ℕ} (ha : a<ℓ-1) (hb : b<ℓ-1) (hi : ℓ-1≤a+b) :
    (∑ x : F, x^a*(1-x)^b) ≠ 0 := by
  let j := ℓ-1-a
  have jle : j≤b := by unfold j; omega
  rw [expand,sum_eq_single_of_mem j (mem_range.mpr (by omega : j<b+1))]
  · have nz : (b.choose j:F) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro dv
      have f : ℓ ∣ Nat.factorial b := by
        rw [←Nat.choose_mul_factorial_mul_factorial jle]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _
      have := hl.out.dvd_factorial.mp f
      omega
    rw [power (a+j) (by unfold j;omega),show a+j=ℓ-1 by unfold j;omega,ite_eq_left (dvd_refl _)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz)
      (neg_ne_zero.mpr one_ne_zero)
  intro i hi' ne
  have := mem_range.mp hi'
  have nd : ¬ ℓ-1 ∣ a+i := by
    rintro ⟨c,hc⟩
    have small : c<2 := by
      by_contra! hc'
      have le := Nat.mul_le_mul_left (ℓ-1) hc'
      omega
    interval_cases c <;> simp at hc <;> unfold j at ne <;> omega
  rw [power (a+i) (by omega),ite_eq_right nd,mul_zero]

theorem iff {a b : ℕ} (ha : a<ℓ-1) (hb : b<ℓ-1) :
    (∑ x : F, x^a*(1-x)^b) = 0 ↔ a+b<ℓ-1 :=
  ⟨fun e => lt_of_not_ge fun hi => upper ha hb hi e,VariableOrbitJacobiVanishing.below⟩

#print axioms upper
#print axioms iff

end
end Proofs.Beal.VariableOrbitRoomUpper
