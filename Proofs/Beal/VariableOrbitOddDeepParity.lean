module

public import Proofs.Beal.VariableOrbitOddDeepTransform
import Mathlib.Tactic

/-! # Reflection of an adaptive correlation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepParity
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit VariableOrbitOddDeepTransform
/-- Geometric part of the correlation, with an independent second base. -/
def psi (l u t : F) : F := ∑ x : F, W l x * u^(x*t).val

theorem opposite (hl : 3<q) {l : F} (ne : l≠1) {y : F} (ny : y≠0) :
    (1-l) * (Z l y + Z l (-y)) = (1+l) - (l^y.val + l^(-y).val) := by
  have den : 1-l ≠ 0 := sub_ne_zero.mpr ne.symm
  rw [Z,Z,add_add_add_comm,reflect hl ny,←add_div,mul_add,
    mul_div_cancel₀ _ den]
  ring

theorem identity (hl : 3<q) {l b : F} (ne : l≠1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*b)
    {t : F} (ht : t≠0) :
    psi l l t + psi l l (-t) = (1+l) * ∑ x : F, W l x := by
  have e : (1-l) * ((∑ x : F, W l x * Z l (x*t)) + ∑ x : F, W l x * Z l (x*(-t))) =
      (1+l) * (∑ x : F, W l x) - (psi l l t + psi l l (-t)) := by
    simp only [psi,←sum_add_distrib,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases z : x=0
    · simp [W,z]
    rw [mul_neg x t,←mul_add,←mul_add]
    linear_combination W l x * opposite hl ne (mul_ne_zero z ht)
  rw [eq,eq,neg_mul,add_neg_cancel,mul_zero] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem total {l : F} (ne : l≠1) :
    ∑ t : F, psi l l t = ∑ x : F, W l x := by
  rw [show (∑ t : F, psi l l t) = _ from
    sum_comm (s:=univ) (t:=univ) (f:=fun (t x : F) => W l x * l^(x*t).val)]
  apply sum_congr rfl
  intro x _
  by_cases z : x=0
  · simp [W,z]
  have e : (∑ t : F, l^(x*t).val) = ∑ t : F, l^t.val :=
    Equiv.sum_comp (Equiv.mulLeft₀ x z) (fun t => l^t.val)
  rw [←mul_sum,e,VariableOrbitRayFourier.to_range (p:=q) (fun n => l^n),
    VariableOrbitOddDeepEuler.geom ne,mul_one]

theorem weight (hl : 3<q) {l b : F} (ne : l≠1) (nm : l≠ -1)
    (eq : ∀ t : F, (∑ x : F, W l x * Z l (x*t)) = t*b) :
    ∑ x : F, W l x = 0 := by
  let v := ∑ x : F, W l x
  let K := (1+l)*v
  have e (t : F) : psi l l t + psi l l (-t) = (if t=0 then 2*v-K else 0) + K := by
    by_cases z : t=0
    · simp [z,psi,v,two_mul]
    rw [ite_eq_right z,zero_add]
    exact identity hl ne eq z
  have r := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun t _ => e t)
  have y : (∑ t : F, psi l l (-t)) = ∑ t : F, psi l l t :=
    Equiv.sum_comp (Equiv.neg F) (psi l l)
  rw [sum_add_distrib,y,total ne,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero] at r
  have nk : K=0 := by
    change v+v = 2*v-K at r
    linear_combination r
  exact (mul_eq_zero.mp nk).resolve_left (fun h => nm (eq_neg_of_add_eq_zero_right h))

#print axioms identity
#print axioms weight

end
end Proofs.Beal.VariableOrbitOddDeepParity
