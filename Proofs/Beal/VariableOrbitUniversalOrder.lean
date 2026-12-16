module

public import Proofs.Beal.VariableOrbitProgressionFamily
public import Proofs.Beal.VariableOrbitProgressionReal
import Mathlib.Tactic

/-! # The real dual forces the group order to be a unit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitUniversalOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitProgressionReal (units)
open VariableOrbitProgressionConvolution (two_ne)
open VariableOrbitProgressionFamily (Linear)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

theorem total {v L : ZMod p → F} {c : F} (d : Dual v L c) :
    (∑ j : U, ((if (j:ZMod p)=1 ∨ (j:ZMod p)= -1 then (1:F) else 0)-c)) = 0 := by
  have zero := d.total
  rw [units L d.zero] at zero
  have e (j : U) := d.coeff j j.ne_zero
  simp only [←e,units (fun r : ZMod p => L r * v (r * _)) (by rw [d.zero,zero_mul])]
  rw [sum_comm]
  have eq (i : U) : ∑ j : U, v ((i:ZMod p)*(j:ZMod p)) = ∑ j : U, v (j:ZMod p) :=
    Equiv.sum_comp (Equiv.mulLeft i) (fun j : U => v (j:ZMod p))
  simp only [←mul_sum,eq,←sum_mul,zero,zero_mul]

theorem offset (large : 2<p) {v L : ZMod p → F} {c : F} (d : Dual v L c) :
    ((p:F)-1)*c = 2 := by
  have ne : (1:ZMod p) ≠ -1 := by
    intro e
    have z : (2:ZMod p)=0 := by linear_combination e
    rw [←Nat.cast_two,ZMod.natCast_eq_zero_iff] at z
    exact Nat.not_dvd_of_pos_of_lt (by decide) large z
  have eq (j : U) : (if (j:ZMod p)=1 ∨ (j:ZMod p)= -1 then (1:F) else 0) =
      (if j=1 then (1:F) else 0) + (if j= -1 then (1:F) else 0) := by
    have a : j=1 ↔ (j:ZMod p)=1 := by rw [←Units.val_inj,Units.val_one]
    have b : j= -1 ↔ (j:ZMod p)= -1 := by rw [←Units.val_inj,Units.val_neg,Units.val_one]
    simp only [a,b]
    split_ifs <;> grind
  have z := total d
  simp only [eq,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul,ZMod.card_units,Nat.cast_sub hp.out.one_le,Nat.cast_one] at z
  linear_combination -z

theorem necessary (large : 2<p) (odd : Odd q) (l : Linear p q) : (p:F)≠1 := by
  obtain ⟨D,L,c,d⟩ := l.digits
  have e := offset large d
  intro h
  rw [h,sub_self,zero_mul] at e
  exact two_ne odd e.symm

#print axioms offset
#print axioms necessary

end
end Proofs.Beal.VariableOrbitUniversalOrder
