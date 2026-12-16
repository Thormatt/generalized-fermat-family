module

public import Proofs.Beal.VariableOrbitOddDeepCeil
public import Proofs.Beal.VariableOrbitOddDeepEuler
import Mathlib.Tactic

/-! # From adaptive cuts to a multiplicative correlation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepTransform
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit VariableOrbitOddDeepCeil VariableOrbitOddDeepEuler
def Z (l x : F) : F := digit x + (1-l^x.val)/(1-l)

def W (l x : F) : F := l^x.val * x⁻¹

def constTerm (l a : F) : F := a + ∑ n ∈ Ico 1 q, l^n * (n:F)⁻¹ * raw q n

private theorem indexed (l t : F) :
    (∑ n ∈ Ico 1 q, l^n * (n:F)⁻¹ * Z l ((n:F)*t)) =
      ∑ x : F, W l x * Z l (x*t) := by
  have s := VariableOrbitRayFourier.to_range (p:=q)
    (fun n => l^n * (n:F)⁻¹ * Z l ((n:F)*t))
  rw [←sum_range_add_sum_Ico _ hq.out.one_le, sum_range_one] at s
  simp only [ZMod.natCast_zmod_val, Nat.cast_zero, inv_zero, mul_zero, zero_mul, zero_add] at s
  exact s.symm

private theorem summand (hl : 3<q) {l : F} (nl : l≠0) {h : ℕ} (dh : q-1∣h)
    {n : ℕ} (hn : n ∈ Ico 1 q) :
    (-(l^n)*(n:F)⁻¹)*((↑((n*h+q-1)/q : ℕ) : F) - (1-l^((n*h+q-1)/q))/(1-l)) =
      (h:F)*(l^n * (n:F)⁻¹ * raw q n) +
      l^n * (n:F)⁻¹ * Z l ((n:F) * (-(h:F))) + l^n * raw q h := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hn
  have nz : (n:F)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [rounding hl, exponential nl dh, Z, mul_neg, neg_mul (n:F) (h:F)]
  linear_combination l^n * raw q h * inv_mul_cancel₀ nz

theorem transform (hl : 3<q) {l a : F} (nl : l≠0) (ne : l≠1)
    (cuts : ∀ t : F, t≠0 → ∃ h : ℕ, 0<h ∧ q-1∣h ∧ (h:F)=t ∧
      (h:F)*a + ∑ n ∈ Ico 1 q, (-(l^n)*(n:F)⁻¹)*
        ((↑((n*h+q-1)/q : ℕ) : F) - (1-l^((n*h+q-1)/q))/(1-l)) = 0) (t : F) :
    (∑ x : F, W l x * Z l (x*t)) = t*constTerm l a := by
  by_cases ht : t=0
  · have h0 : Z l 0=0 := by
      simp only [Z,digit,raw,ZMod.val_zero,Nat.cast_zero,pow_zero,sub_self,zero_div,add_zero]
      have d := VariableOrbitSlopeCarry.read (q:=q) (x:=0) (b:=0)
        (by rw [zero_pow hq.out.ne_zero,sub_zero,mul_zero])
      exact d.trans (map_zero _)
    simp [ht,h0]
  obtain ⟨h,_,dh,eq,c⟩ := cuts (-t) (neg_ne_zero.mpr ht)
  rw [sum_congr rfl (fun n hn => summand hl nl dh hn),
    sum_add_distrib,sum_add_distrib, ←mul_sum, ←sum_mul,
    proper ne,zero_mul,add_zero,eq,neg_neg,indexed] at c
  unfold constTerm
  linear_combination c

#print axioms transform

end
end Proofs.Beal.VariableOrbitOddDeepTransform
