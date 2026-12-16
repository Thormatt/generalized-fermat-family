module

public import Proofs.Beal.VariableOrbitTwinSevenFourier
public import Proofs.Beal.VariableOrbitTwinScore
public import Proofs.Beal.VariableOrbitTwinSevenTable
import Mathlib.Tactic

/-! # A nonzero projected derivative for the exceptional split character at 113 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenVisible
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open scoped VariableOrbitTwinHist1583 VariableOrbitTwinSevenBase
open VariableOrbitTwinSevenTable (table coeff weight)
open VariableOrbitTwinSevenFourier (list)
open VariableOrbitTwinSevenWeight (raw)
open VariableOrbitRoomDifference (score)
open VariableOrbitTwinScore (eval)
open VariableOrbitRoomRoot (index)
open VariableAwayFields (Range)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
local notation "Q" => ZMod 113

theorem first : eval 7 113 323 47 1 raw list = 100 := by decide +kernel
theorem second : eval 7 113 323 47 (7-1) raw list = 13 := by decide +kernel

theorem root_index : index 7 113 = 323 := by
  have inv := VariableOrbitRoomRoot.inverse (p:=7) (q:=113) ⟨by decide,by decide⟩
  have b : (7+113)*323 ≡ 1 [MOD 7*113] := by decide
  have cop : Nat.Coprime (7*113) (7+113) := by decide
  have e := Nat.ModEq.cancel_left_of_coprime cop (inv.trans b.symm)
  exact e.eq_of_lt_of_lt (ZMod.val_lt _) (by decide)

theorem digit (h : Range 7 113) : score (table h) 47 (16:Q) = 87 := by
  have mt (j : ℕ) (hj : j<7) :
      (list j:Q) = VariableOrbitRoomFourier.moment (table h).coeff 1583 47 ((16:Q)^j) := by
    rw [coeff]
    exact VariableOrbitTwinSevenFourier.table j hj
  rw [VariableOrbitTwinScore.difference (table h) VariableOrbitTwinSevenPlaces.hw.pow_eq_one
    raw list (weight h) mt,root_index,first,second]
  decide +kernel

theorem live (h : Range 7 113) : score (table h) 47 (16:Q) ≠ 0 := by
  rw [digit]
  decide +kernel

#print axioms first
#print axioms second
#print axioms root_index
#print axioms digit
#print axioms live

end
end Proofs.Beal.VariableOrbitTwinSevenVisible
