module

public import Proofs.Beal.VariableOrbitTwinSevenLift
public import Proofs.Beal.VariableOrbitRoomIndexChar
public import Proofs.Beal.VariableOrbitRoomNull
import Mathlib.Tactic

/-! # The explicit residual null vector at conductor 791 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenWeight
set_option maxHeartbeats 2400000
set_option maxRecDepth 7800

open scoped VariableOrbitTwinSevenRow
open VariableOrbitTwinSevenRow (p7 p113 o113)
open VariableOrbitRoomIndexChar (product formula)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMLift (red value)
open VariableOrbitCMTeich (lift reduce)
open VariableAwayFields (Range)

local notation "N" => (7*113:ℕ)
local notation "U" => (ZMod N)ˣ
local notation "Q" => ZMod 113

noncomputable def v (i : U) : Q := product 7 113 64 i

theorem mem (h : Range 7 113) : v ∈ VariableOrbitCMLine.space 113 (kernel h) := by
  apply (VariableOrbitCMLine.character _ (product 7 113 64)).mp
  have e : red 113 (value (kernel h) ((lift 113).comp (product 7 113 64))) = 0 := by
    rw [VariableOrbitCMWeightSum.at_index h _ o113.out 64 (formula 64),
      VariableOrbitTwinSevenLift.lifted]
    decide +kernel
  simp only [value,map_sum,map_mul,map_intCast,MonoidHom.comp_apply,reduce] at e
  exact e

def raw (i : ℕ) : ℕ :=
  (if i%7=0 then 0 else if i%7=1 ∨ i%7=2 ∨ i%7=4 then 1 else 112) * (i%113)^64 % 113

private theorem sign (i : ℕ) (nd : ¬7∣i) :
    (legendreSym 7 (i:ℤ) : Q) =
      ((if i%7=0 then 0 else if i%7=1 ∨ i%7=2 ∨ i%7=4 then 1 else 112:ℕ):Q) := by
  let u := ZMod.unitOfCoprime i (p7.out.coprime_iff_not_dvd.mpr nd).symm
  have eq : legendreSym 7 (i:ℤ) = legendreSym 7 (u.val.val:ℤ) := by
    rw [legendreSym,legendreSym,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
    rfl
  have test : ∀ x : ZMod 7, x^3=1 ↔ x.val=1 ∨ x.val=2 ∨ x.val=4 := by decide +kernel
  have iff : u^3 = 1 ↔ i%7=1 ∨ i%7=2 ∨ i%7=4 := by
    rw [←Units.val_inj,Units.val_pow_eq_pow_val,Units.val_one,test]
    change ((i:ZMod 7).val=1 ∨ (i:ZMod 7).val=2 ∨ (i:ZMod 7).val=4) ↔ _
    simp only [ZMod.val_natCast]
  rw [eq,VariableOrbitTwinSevenRow.legendre,ite_eq_right (mt Nat.dvd_of_mod_eq_zero nd)]
  by_cases c : u^3=1
  · rw [ite_eq_left c,ite_eq_left (iff.mp c)]
    decide +kernel
  · rw [ite_eq_right c,ite_eq_right (mt iff.mpr c)]
    decide +kernel

theorem weight (i : ZMod N) : VariableOrbitRoomNull.weight v i = raw i.val := by
  rw [VariableOrbitRoomNull.weight]
  split
  next cop =>
    have nd := p7.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp cop).1.symm
    have eq : (ZMod.unitOfCoprime i.val cop).val = i := ZMod.natCast_zmod_val _
    rw [v,formula,eq,sign i.val nd,←ZMod.natCast_mod i.val 113,←Nat.cast_pow,
      ←Nat.cast_mul,ZMod.val_natCast,raw]
  next nco =>
    unfold raw
    by_cases a : 7∣i.val
    · simp [Nat.mod_eq_zero_of_dvd a]
    have b : 113∣i.val := by
      by_contra nb
      exact nco (Nat.coprime_mul_iff_right.mpr
        ⟨(p7.out.coprime_iff_not_dvd.mpr a).symm,(p113.out.coprime_iff_not_dvd.mpr nb).symm⟩)
    simp [Nat.mod_eq_zero_of_dvd b]

#print axioms mem
#print axioms weight

end Proofs.Beal.VariableOrbitTwinSevenWeight
