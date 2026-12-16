module

public import Proofs.Beal.VariableOrbitTwinSevenBase
public import Proofs.Beal.VariableOrbitTwinBright
public import Proofs.Beal.VariableScalarLift
import Mathlib.Tactic

/-! # Split-place shifts and equal-branch tests at 113 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenPlaces
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitTwinSevenBase
open VariableScalarLift (EqualException)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayShiftLocal (evaluate visible)
open VariableOrbitRaySlopeMod (binary binary_spec)

theorem hw : IsPrimitiveRoot (16:ZMod 113) 7 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime (by decide +kernel) (by decide))

theorem gen : IsPrimitiveRoot ((3:ℕ):ZMod 113) (113-1) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  refine (orderOf_eq_iff (by decide : 0<113-1)).mpr ⟨by decide +kernel,?_⟩
  have ck : ∀ j : Fin (113-1), 0<j.val → ((3:ℕ):ZMod 113)^j.val ≠ 1 := by decide +kernel
  exact fun j lt => ck ⟨j,lt⟩

theorem equal : ¬EqualException 7 113 0 := by unfold EqualException; decide +kernel
theorem ramified : ¬EqualException 7 113 1 := by unfold EqualException; decide +kernel

theorem axis (h : VariableAwayFields.Range 7 113) (odd : Odd 113) :
    ∀ u : (ZMod 7)ˣ, VariableSplitWitt.Shift h .axis odd (primitive hw u.ne_zero) := by
  have ck : ∀ j : Fin 7, j.val ≠ 0 →
      evaluate 7 113 (binary 113) .axis ((16:ZMod 113)^j.val) ≠ 0 := by decide +kernel
  intro u
  refine (visible (binary_spec 113) h .axis odd (primitive hw u.ne_zero)).mpr ?_
  exact ck ⟨(u:ZMod 7).val,(u:ZMod 7).val_lt⟩ (fun e =>
    u.ne_zero ((ZMod.val_eq_zero _).mp e))

theorem infinity : VariableOrbitTwinBright.Test 7 (16:ZMod 113) :=
  VariableOrbitTwinBright.check_iff.mp (by decide +kernel)

#print axioms hw
#print axioms gen
#print axioms equal
#print axioms ramified
#print axioms axis
#print axioms infinity

end
end Proofs.Beal.VariableOrbitTwinSevenPlaces
