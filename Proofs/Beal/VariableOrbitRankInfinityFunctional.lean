module

public import Proofs.Beal.VariableOrbitRayShiftDual
import Mathlib.Tactic

/-! # The real dual row as an additive functional on residue functions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityFunctional
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

open Finset VariableFoldedMatrix
open VariableOrbitRayShiftFourier (project vanishing)
open VariableOrbitRayShiftFoldDual (row formula projection)
open VariableOrbitRayShiftDouble (d)
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitDual (Dual)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "ι" => ZMod.castHom (dvd_refl q) K
local notation "u" => RingEquiv.symm (ZMod.finEquiv p)

def cut (L : P → Q) (w : K) : (K → K) →+ K where
  toFun f := ∑ x : P, ι (L x) * project w p (u x⁻¹).val f
  map_zero' := by simp [project]
  map_add' f g := by simp only [project,Pi.add_apply,add_div,sum_add_distrib,mul_add]

omit hq [Finite K] in
theorem apply_cut (L : P → Q) (w : K) (f : K → K) :
    cut L w f = ∑ x : P, ι (L x) * project w p (u x⁻¹).val f := rfl

variable (hw : IsPrimitiveRoot w p) {D : DigitData p q}
    {L : ZMod p → ZMod q} {c : ZMod q} (dual : Dual (vector D) L c)
include hw dual

omit [Finite K] in
theorem annihilate (f : K → K) (zero : ∀ z : K, IsPrimitiveRoot z p → f z=0) :
    cut L w f = 0 := by
  simp only [apply_cut,vanishing hw f zero,←sum_mul,←map_sum,dual.total,map_zero,zero_mul]

omit [Finite K] in
theorem agree {f g : K → K} (eq : ∀ z : K, IsPrimitiveRoot z p → f z = g z) :
    cut L w f = cut L w g := by
  rw [←sub_eq_zero,←map_sub]
  exact annihilate hw dual _ (fun z hz => sub_eq_zero.mpr (eq z hz))

theorem atom {n : ℕ} (nz : (n:P) ≠ 0) :
    cut L w (fun z => d q (z^n)) =
      -((p:K)*ι ((if (n:P)=1 ∨ (n:P)= -1 then (1:Q) else 0) - c)) := by
  have co := hp.out.coprime_iff_not_dvd.mpr ((ZMod.natCast_eq_zero_iff n p).not.mp nz)
  have eq := agree hw dual (f:=fun z => d q (z^n)) (g:= -(fun z => row D (z^n)))
    (fun z hz => formula (hz.pow_of_coprime n co.symm) D)
  rw [eq,map_neg,neg_inj,←dual.coeff (n:P) nz,apply_cut,map_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [projection hw D x nz,map_mul,mul_comm x]
  ring

#print axioms annihilate
#print axioms atom

end
end Proofs.Beal.VariableOrbitRankInfinityFunctional
