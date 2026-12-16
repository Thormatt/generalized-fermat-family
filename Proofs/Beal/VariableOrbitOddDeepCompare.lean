module

public import Proofs.Beal.VariableOrbitOddDeepSwap
import Mathlib.Tactic

/-! # Changing the base of a single geometric cut -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepCompare
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit VariableOrbitOddDeepCeil VariableOrbitOddDeepEuler
open VariableOrbitOddDeepTransform VariableOrbitOddDeepParity
private theorem indexed (l u t : F) :
    (∑ n ∈ Ico 1 q, l^n * (n:F)⁻¹ * Z u ((n:F)*t)) =
      ∑ x : F, W l x * Z u (x*t) := by
  have s := VariableOrbitRayFourier.to_range (p:=q)
    (fun n => l^n * (n:F)⁻¹ * Z u ((n:F)*t))
  rw [←sum_range_add_sum_Ico _ hq.out.one_le, sum_range_one] at s
  simp only [ZMod.natCast_zmod_val, Nat.cast_zero, inv_zero, mul_zero, zero_mul, zero_add] at s
  exact s.symm

private theorem summand (hl : 3<q) {l : F} {u : F} (nu : u≠0) {h : ℕ} (dh : q-1∣h)
    {n : ℕ} (hn : n ∈ Ico 1 q) :
    (-(l^n)*(n:F)⁻¹)*((↑((n*h+q-1)/q : ℕ) : F) - (1-u^((n*h+q-1)/q))/(1-u)) =
      (h:F)*(l^n * (n:F)⁻¹ * raw q n) +
      l^n * (n:F)⁻¹ * Z u ((n:F) * (-(h:F))) + l^n * raw q h := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hn
  have nz : (n:F)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [rounding hl, exponential nu dh, Z, mul_neg, neg_mul (n:F) (h:F)]
  linear_combination l^n * raw q h * inv_mul_cancel₀ nz


theorem compare (hl : 3<q) {l u a : F} (ne : l≠1) (nm : l≠ -1)
    (nu : u≠0) (un : u≠1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*constTerm l a)
    {h : ℕ} (dh : q-1∣h)
    (e : (h:F)*a + ∑ n ∈ Ico 1 q, (-(l^n)*(n:F)⁻¹)*
        ((↑((n*h+q-1)/q : ℕ) : F) - (1-u^((n*h+q-1)/q))/(1-u)) = 0) :
    psi l u (-(h:F)) = 0 := by
  rw [sum_congr rfl (fun n hn => summand hl nu dh hn),
    sum_add_distrib,sum_add_distrib, ←mul_sum, ←sum_mul,
    proper ne,zero_mul,add_zero,indexed] at e
  have r := eq (-(h:F))
  have v : (∑ x : F, W l x * Z u (x * (-(h:F)))) =
      (∑ x : F, W l x * Z l (x * (-(h:F)))) := by
    unfold constTerm at r
    linear_combination e - r
  have form (s t : F) : (∑ x : F, W l x * Z s (x*t)) =
      (∑ x : F, W l x * digit (x*t)) + ((∑ x : F, W l x) - psi l s t)/(1-s) := by
    simp only [Z,psi,mul_add,←mul_div_assoc,mul_sub,mul_one,sum_add_distrib,
      ←sum_div,sum_sub_distrib]
  rw [form,form,weight hl ne nm eq,VariableOrbitOddDeepSwap.vanish hl ne nm eq,
    sub_zero,zero_div,add_zero,add_eq_left,zero_sub] at v
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right (sub_ne_zero.mpr un.symm))

#print axioms compare

end
end Proofs.Beal.VariableOrbitOddDeepCompare
