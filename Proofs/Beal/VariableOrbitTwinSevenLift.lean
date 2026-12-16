module

public import Proofs.Beal.VariableOrbitTwinSevenUnique
public import Proofs.Beal.VariableOrbitCMWeightInterval
import Mathlib.Tactic

/-! # The single Teichmüller lift at conductor 791

For the only possible residual character, six short intervals compute
the lifted sum. It is 36 · 113 modulo 113².
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenLift
set_option maxHeartbeats 2600000
set_option maxRecDepth 7800

open Finset
open VariableOrbitTwinSevenRow (six legendre indices o113)
open scoped VariableOrbitTwinSevenRow
open VariableAwayFields (Range)
open VariableOrbitCMWeightInterval (block short)
open VariableOrbitCMWeightSum (total)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMTeich (lift)
open VariableOrbitCMLift (value)
open VariableOrbitCMLine (zero)

local notation "U" => (ZMod (7*113))ˣ
local notation "R" => ZMod (113^2)

/-- Reduce after the 113rd power before applying the residual exponent. -/
def acc : ℕ → ℕ
  | 0 => 0
  | n+1 => (acc n + ((n+1)^113 % 113^2)^64) % 113^2

theorem cast (n : ℕ) : (acc n : R) = block 113 64 n := by
  unfold block
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc,ZMod.natCast_mod,Nat.cast_add,ih,Nat.cast_pow,ZMod.natCast_mod,
      Nat.cast_pow,←pow_mul,sum_Ico_succ_top (Nat.succ_pos n)]

theorem compressed : short 7 113 64 = 7797 := by
  obtain ⟨a,b,c,d,e,f⟩ := indices
  rw [short,six,a,b,c,d,e,f]
  simp only [legendre,←cast]
  decide +kernel

theorem lifted (h : Range 7 113) : total h 64 = 4068 := by
  rw [VariableOrbitCMWeightInterval.formula h (by decide) (by decide)
    (by decide) (by decide),compressed]
  decide +kernel

theorem nonzero (h : Range 7 113) (χ : U →* (ZMod 113)ˣ) (hz : zero (kernel h) χ) :
    value (kernel h) ((lift 113).comp χ) ≠ 0 := by
  have repr := VariableOrbitTwinSevenUnique.formula h ((Units.coeHom _).comp χ) hz
  rw [VariableOrbitCMWeightSum.at_index h χ o113.out 64 repr,lifted]
  decide +kernel

#print axioms cast
#print axioms compressed
#print axioms lifted
#print axioms nonzero

end Proofs.Beal.VariableOrbitTwinSevenLift
