module

public import Proofs.Beal.VariableOrbitRayShiftOrbitDual
public import Proofs.Beal.VariableOrbitRayShiftCompare
import Mathlib.Tactic

/-! # Visibility follows from the real unit test on a transitive real orbit

The two assumptions are the real inverse row and transitivity of powers
of q up to sign. No separate digit table is needed on any of the branches.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftDual
open VariableCusp VariableSplitWitt VariableFoldedMatrix
open VariableOrbitRayShiftOrbit (Full)
open VariableOrbitRayUnitDual (Dual)
open VariableOrbitRayUnitFold (vector)
noncomputable section
set_option maxHeartbeats 1300000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K : Type*} [Field K] [CharP K q] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (br : Branch) (odd : Odd q)
    (hw : IsPrimitiveRoot w p) (large : 7 ≤ p)
    {D : DigitData p q} {A : ZMod p → ZMod q} {c : ZMod q}

omit hq in
theorem full (size : 2*orderOf ((q:ZMod p)^2) = p-1) : Full p q := by
  intro j pos lt
  have hj : (j:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt pos lt
  have e : ((j:ZMod p)^2)^orderOf ((q:ZMod p)^2) = 1 := by
    rw [←pow_mul,size,ZMod.pow_card_sub_one_eq_one hj]
  let _ : NeZero (orderOf ((q:ZMod p)^2)) := ⟨by have := hp.out.one_lt;omega⟩
  obtain ⟨n,_,eq⟩ := (IsPrimitiveRoot.orderOf ((q:ZMod p)^2)).eq_pow_of_pow_eq_one e
  rw [pow_right_comm,←Nat.cast_pow] at eq
  refine ⟨n,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with a|a
  · left
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt lt] using congrArg ZMod.val a
  · right
    have f := congrArg ZMod.val a
    let _ : NeZero (j:ZMod p) := ⟨hj⟩
    rwa [ZMod.val_natCast,ZMod.val_neg_of_ne_zero,ZMod.val_natCast_of_lt lt] at f

omit hq in
theorem square_order (degree : Odd (orderOf (q:ZMod p))) :
    orderOf ((q:ZMod p)^2)=orderOf (q:ZMod p) :=
  Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree)

include large

theorem visible (orbit : Full p q) (dual : Dual (vector D) A c) : Shift h br odd hw := by
  by_contra no
  obtain ⟨r,b,eq⟩ := VariableOrbitRayShiftOrbitDual.relation h br odd hw D orbit no
  exact VariableOrbitRayShiftCompare.impossible dual large eq

theorem of_square (size : 2*orderOf ((q:ZMod p)^2)=p-1) (dual : Dual (vector D) A c) :
    Shift h br odd hw :=
  visible h br odd hw large (full size) dual

theorem of_degree (degree : Odd (orderOf (q:ZMod p)))
    (size : 2*orderOf (q:ZMod p)=p-1) (dual : Dual (vector D) A c) :
    Shift h br odd hw :=
  of_square h br odd hw large (by rw [square_order degree,size]) dual

#print axioms full
#print axioms visible
#print axioms of_square
#print axioms of_degree

end
end Proofs.Beal.VariableOrbitRayShiftDual
