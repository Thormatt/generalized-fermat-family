module

public import Proofs.Beal.VariableOrbitRayUnitEquation
import Mathlib.Tactic

/-! # A single dual row recovers all circular exponents

Right multiplication of the argument translates a row detecting the pair
±1 into a row detecting ±k.  The constant offset cancels in a difference.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitDual
open Finset NumberField VariableUnits VariableOrbitRayUnitEquation
noncomputable section
set_option maxHeartbeats 1100000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

structure Dual (v L : P → Q) (c : Q) : Prop where
  zero : L 0 = 0
  total : ∑ r, L r = 0
  coeff : ∀ j : P, j ≠ 0 →
    ∑ r, L r * v (r*j) = (if j=1 ∨ j= -1 then 1 else 0) - c

theorem value (i : J p) : (index i).val = i.val+2 := by
  rw [index,ZMod.val_natCast_of_lt (by have := i.isLt; omega)]

theorem nonzero (i : J p) : index i ≠ 0 := by
  apply (ZMod.val_ne_zero _).mp
  rw [value]
  omega

theorem base (i : J p) : ¬ ((1:P) = index i ∨ (1:P) = -index i) := by
  let _ : NeZero (index i) := ⟨nonzero i⟩
  have h := i.isLt
  rintro (e|e)
  · have a := congrArg ZMod.val e
    rw [ZMod.val_one'' hp.out.ne_one,value] at a
    omega
  · have a := congrArg ZMod.val e
    rw [ZMod.val_one'' hp.out.ne_one,ZMod.val_neg_of_ne_zero (index i),value] at a
    omega

theorem tests (j i : J p) : (index j = index i ∨ index j = -index i) ↔ j=i := by
  let _ : NeZero (index i) := ⟨nonzero i⟩
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨?_,fun e => Or.inl (congrArg index e)⟩
  rintro (e|e)
  · have a := congrArg ZMod.val e
    rw [value,value] at a
    exact Fin.ext (by omega)
  · have a := congrArg ZMod.val e
    rw [value,ZMod.val_neg_of_ne_zero (index i),value] at a
    omega

variable {v L : ZMod p → ZMod q} {c : ZMod q} (dual : Dual v L c)
include dual

theorem translated (k j : P) (nk : k ≠ 0) (nj : j ≠ 0) :
    ∑ r, L (r*k) * v (r*j) = (if j=k ∨ j= -k then 1 else 0) - c := by
  have eq := dual.coeff (j/k) (div_ne_zero nj nk)
  rw [←Equiv.sum_comp (Equiv.mulRight₀ k nk) (fun r => L r * v (r*(j/k)))] at eq
  have aux (r : P) : r*k*(j/k) = r*j := by field_simp
  simp only [Equiv.mulRight₀_apply,aux,div_eq_iff nk,one_mul,neg_one_mul] at eq
  exact eq

theorem extract (i j : J p) :
    ∑ r, L (r*index i) * (v (r*index j) - v r) = if j=i then 1 else 0 := by
  have b := translated dual (index i) 1 (nonzero i) one_ne_zero
  simp only [mul_one,ite_eq_right (base i)] at b
  simp only [mul_sub,sum_sub_distrib,translated dual _ _ (nonzero i) (nonzero j),b,tests]
  ring

theorem recover {e : Word p q} (h : Common v e) : e = 0 := by
  obtain ⟨t,ht⟩ := h
  funext i
  change e i = 0
  have total : ∑ r, L (r*index i) = 0 :=
    (Equiv.sum_comp (Equiv.mulRight₀ (index i) (nonzero i)) L).trans dual.total
  calc
    e i = ∑ j, e j * (if j=i then (1:Q) else 0) := by simp
    _ = ∑ j, ∑ r, L (r*index i) * (e j * (v (r*index j) - v r)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [←extract dual i j,mul_sum]
      exact sum_congr rfl fun r _ => mul_left_comm _ _ _
    _ = ∑ r, L (r*index i) * t := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [←mul_sum]
      by_cases nr : r=0
      · rw [nr,zero_mul,dual.zero,zero_mul,zero_mul]
      rw [ht r nr]
    _ = 0 := by rw [←sum_mul,total,zero_mul]

theorem detect {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    {w : Q} (hl : 2 < q) (odd : Odd q) (hw : IsPrimitiveRoot w p) (eq : row w = v) :
    VariableRealUnit.UnitDetection q K := by
  refine unit_detection_of_embed hz hl fun e y r hr hd => ?_
  apply recover dual
  rw [←eq]
  exact common hz odd hw e y r hr hd

#print axioms recover
#print axioms detect

end
end Proofs.Beal.VariableOrbitRayUnitDual
