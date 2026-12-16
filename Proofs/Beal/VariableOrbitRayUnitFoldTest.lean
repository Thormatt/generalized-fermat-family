module

public import Proofs.Beal.VariableOrbitRayUnitFold
public import Proofs.Beal.VariableOrbitRayUnitNorm
public import Proofs.Beal.VariableOrbitRayUnitRows
import Mathlib.Tactic

/-! # Real-unit detection by one folded row

No residue degree, primitive root in the residue field, or ordering of the
two primes is assumed. The real index formula is only used for norm classes.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnitFoldTest
open Finset NumberField VariableUnits VariableFoldedMatrix
open VariableOrbitRayUnitEquation (index Common)
open VariableOrbitRayUnitDual (Dual recover value)
open VariableOrbitRayUnitFold (vector vector_neg entry)
open VariableOrbitRayUnitIndex (Index)
open VariableOrbitRayUnitTransfer (Test)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

theorem representatives (x : P) (nx : x ≠ 0) :
    x=1 ∨ x= -1 ∨ ∃ i : J p, x=index i ∨ x= -index i := by
  have pos := ZMod.val_pos.mpr nx
  have lt := x.val_lt
  have h (y : P) (lo : 1<y.val) (hi : y.val ≤ (p-1)/2) :
      ∃ i : J p, y=index i := by
    refine ⟨⟨y.val-2,by omega⟩,ZMod.val_injective p ?_⟩
    rw [value]
    exact (Nat.sub_add_cancel lo).symm
  by_cases one : x=1
  · exact Or.inl one
  right
  by_cases minus : x= -1
  · exact Or.inl minus
  right
  by_cases small : x.val ≤ (p-1)/2
  · have a : x.val ≠ 1 := by rwa [←ZMod.val_one'' hp.out.ne_one,Ne,(ZMod.val_injective p).eq_iff]
    obtain ⟨i,hi⟩ := h x (by omega) small
    exact ⟨i,Or.inl hi⟩
  have a : (-x).val ≠ 1 := by
    rw [←ZMod.val_one'' hp.out.ne_one,Ne,(ZMod.val_injective p).eq_iff,neg_eq_iff_eq_neg]
    exact minus
  let _ : NeZero x := ⟨nx⟩
  have v := ZMod.val_neg_of_ne_zero x
  obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := h (-x) (by omega) (by omega)
  exact ⟨i,Or.inr (neg_eq_iff_eq_neg.mp hi)⟩

theorem constant (ne : q ≠ p) (odd : Odd q) (d : DigitData p q) (e : Word p q)
    (eq : ∀ i : J p, ∑ j, VariableMatrix.entry q d.d d.inv i j * e j = 0) :
    Common (vector d) e := by
  let t (a : P) := ∑ j : J p, e j * (vector d (a*index j) - vector d a)
  have inv (i : J p) : t (index i)⁻¹ = t 1 := by
    rw [←sub_eq_zero]
    unfold t
    rw [←sum_sub_distrib]
    refine (sum_congr rfl ?_).trans (eq i)
    intro j _
    rw [entry,← mul_sub,mul_comm]
  have neg (a : P) : t (-a) = t a := by
    simp only [t,neg_mul,vector_neg d ne odd]
  refine ⟨t 1,fun a na => ?_⟩
  change t a = t 1
  conv_lhs => rw [← inv_inv a]
  rcases representatives a⁻¹ (inv_ne_zero na) with ha|ha|⟨i,hi|hi⟩
  · rw [ha,inv_one]
  · rw [ha,inv_neg,inv_one,neg]
  · rw [hi,inv]
  · rw [hi,inv_neg,neg,inv]

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {p} ℚ K] {z : K} (hz : IsPrimitiveRoot z p)
    (ne : q ≠ p) (hl : 2 < q) (d : DigitData p q)
    {L : ZMod p → ZMod q} {c : ZMod q} (dual : Dual (vector d) L c)

include hz ne hl dual in
theorem test : Test q hz := by
  intro e w r hr hd
  apply recover dual
  apply constant ne (hq.out.odd_of_ne_two hl.ne')
  exact equations hz ne hl d _ (circular_embed hz) e w r hr hd

include hz ne hl dual in
theorem detect : VariableRealUnit.UnitDetection q K :=
  unit_detection_of_embed hz hl (test hz ne hl d dual)

include hz ne hl dual in
theorem both (idx : Index p K) :
    VariableRealFactor.NormClasses q K ∧ VariableRealUnit.UnitDetection q K :=
  VariableOrbitRayUnitNorm.both hz hl idx (test hz ne hl d dual)

/-- Natural entries for the existing dual-row verifier, in residue order. -/
def digits (i : ℕ) : ℕ := (vector d (i:P)).val

theorem computed : vector d = VariableOrbitRayUnitRows.vec p q (digits d) := by
  funext i
  rw [VariableOrbitRayUnitRows.vec,digits,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

include hz ne hl in
theorem checked (A : ℕ → ℕ) (b : ℕ)
    (ok : VariableOrbitRayUnitRows.valid p q (digits d) A b) : Test q hz := by
  have pass := VariableOrbitRayUnitRows.sound _ _ _ ok
  rw [←computed] at pass
  exact test hz ne hl d pass

namespace Examples

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def d11 : DigitData 11 7 where
  d := ![0,-5,-1,-5,0,-4,-4,0,-5,-1,-5]
  inv := ![6,4,3,9]
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel

def d7 : DigitData 7 23 where
  d := ![0,-127074,-24860,-81798,-81798,-24860,-127074]
  inv := ![4,5]
  digit_eq := by decide +kernel
  inverse_eq := by decide +kernel

theorem below [IsCyclotomicExtension {11} ℚ K] (h : IsPrimitiveRoot z 11) : Test 7 h :=
  checked h (by decide) (by decide) d11 (fun j => [0,5,5,1,6,4][j]?.getD 0) 3
    (by decide +kernel)

theorem above [IsCyclotomicExtension {7} ℚ K] (h : IsPrimitiveRoot z 7) : Test 23 h :=
  checked h (by decide) (by decide) d7 (fun j => [0,8,17,21][j]?.getD 0) 8
    (by decide +kernel)

#print axioms below
#print axioms above

end Examples

#print axioms constant
#print axioms detect
#print axioms both
#print axioms checked

end
end Proofs.Beal.VariableOrbitRayUnitFoldTest
