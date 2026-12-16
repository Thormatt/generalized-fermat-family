module

public import Proofs.Beal.VariableOrbitTwinHist1583
public import Proofs.Beal.VariableOrbitTwinSevenWeight
public import Proofs.Beal.VariableOrbitRoomCanonical
public import Proofs.Beal.VariableOrbitTwinSevenBase
import Mathlib.Tactic

/-! # The canonical 1583 table for the singular conductor 791 character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenTable
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open scoped VariableOrbitTwinHist1583 VariableOrbitTwinSevenBase
open VariableOrbitTwinHist1583 (hr)
open VariableOrbitTwinSevenWeight (v raw)
open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomLog (hist)
open VariableAwayFields (Range)
local notation "N" => (7*113:ℕ)
local notation "U" => (ZMod (7*113))ˣ

theorem plus : IsUnit (((1:U):ZMod N)+1) := by
  rw [Units.val_one,←Nat.cast_one (R:=ZMod N),←Nat.cast_add]
  exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide +kernel)

def table (h : Range 7 113) : Table N 113 1583 :=
  VariableOrbitRoomCanonical.table h (by decide) (VariableOrbitTwinSevenWeight.mem h) hr 1 plus

theorem coeff (h : Range 7 113) : (table h).coeff = hist hr 1 := by
  unfold table VariableOrbitRoomCanonical.table
  rfl

theorem weight (h : Range 7 113) (i : ZMod N) : (table h).weight i=raw i.val :=
  VariableOrbitTwinSevenWeight.weight i

#print axioms table
#print axioms coeff
#print axioms weight

end
end Proofs.Beal.VariableOrbitTwinSevenTable
