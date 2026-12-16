module

public import Proofs.Beal.VariableOrbitZeta
import Mathlib.Tactic

/-! # Orthogonality for characters trivial on a prescribed subgroup -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFourier
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset DirichletCharacter
open VariableOrbitZeta (Character)
open scoped Classical
variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
variable (H : Subgroup (ZMod N)ˣ)
set_option maxHeartbeats 1800000

def characters : Finset (Character N) :=
  univ.filter fun χ => ∀ h ∈ H, χ (h:ZMod N)=1

theorem mem (χ : Character N) : χ ∈ characters H ↔ ∀ h ∈ H, χ (h:ZMod N)=1 := by
  simp only [characters,mem_filter,mem_univ,true_and]

theorem trivial : (1:Character N) ∈ characters H :=
  (mem H 1).mpr fun h _ => MulChar.one_apply h.isUnit

theorem sum_zero {χ : Character N} (notin : χ ∉ characters H) :
    ∑ h : H, χ (h.val:ZMod N)=0 := by
  rw [mem] at notin
  push Not at notin
  obtain ⟨h,hh,bad⟩ := notin
  refine eq_zero_of_mul_eq_self_left bad ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective (⟨h,hh⟩:H)) _ _
    (fun h' => (map_mul χ _ _).symm)

theorem average (a : U) :
    (∑ χ ∈ characters H, χ (a:ZMod N)) * (Nat.card H:ℂ) =
      if a ∈ H then (N.totient:ℂ) else 0 := by
  have mul (χ : Character N) : (if χ ∈ characters H then χ (a:ZMod N)*(Nat.card H:ℂ) else 0) =
      ∑ h : H, χ ((a:ZMod N)*(h.val:ZMod N)) := by
    simp only [map_mul,←Finset.mul_sum]
    split_ifs with e
    · simp only [(mem H χ).mp e _ (Subtype.property _),sum_const,card_univ,nsmul_eq_mul,
        mul_one,Nat.card_eq_fintype_card]
    rw [sum_zero H e,mul_zero]
  rw [Finset.sum_mul,←show univ.filter (fun χ => χ ∈ characters H)=characters H by ext; simp,
    sum_filter]
  simp_rw [mul]
  rw [sum_comm]
  simp_rw [sum_characters_eq ℂ]
  by_cases e : a ∈ H
  · let b : H := ⟨a⁻¹,H.inv_mem e⟩
    rw [ite_eq_left e,sum_eq_single b]
    · simp [b]
    · intro h _ ne
      rw [ite_eq_right]
      exact fun eq => ne (Subtype.ext (eq_inv_of_mul_eq_one_right (Units.ext eq)))
    · simp
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro h _
  apply ite_eq_right_iff.mpr
  intro eq
  exact (e ((eq_inv_of_mul_eq_one_left (show a*h.val=1 from Units.ext eq)).symm ▸
    H.inv_mem h.property)).elim

theorem card : (characters H).card * Nat.card H = N.totient := by
  have t := average H 1
  simp only [Units.val_one,map_one,sum_const,nsmul_eq_mul,mul_one,H.one_mem,ite_true] at t
  exact_mod_cast t

theorem vanish {a : U} (h : a ∉ H) : ∑ χ ∈ characters H, χ (a:ZMod N)=0 := by
  have t := average H a
  rw [ite_eq_right h] at t
  exact (mul_eq_zero.mp t).resolve_right (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

#print axioms average
#print axioms card
#print axioms vanish

end
end Proofs.Beal.VariableOrbitCMFourier
