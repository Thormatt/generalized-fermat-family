module

public import Proofs.Beal.VariableOrbitTwinSevenRow
import Mathlib.Tactic

/-! # The 55 short moment tests modulo 113

Each row uses only integer additions, powers and reductions. The
coefficient A+C detects the two conjugate cubic values together.
The linear coefficient A+B−C can vanish only for j=64.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinSevenMoments
open Finset
open scoped VariableOrbitTwinSevenRow
open VariableOrbitUniversalRows (partialSum)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

local notation "Q" => ZMod 113

def acc (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (acc j n + (n+1)^j)%113

def check (j : ℕ) : Bool :=
  let a := acc j 16
  let b := acc j 32
  let c := acc j 48
  decide ((a+c)%113 ≠ 0 ∧ ((a+b)%113 = c%113 → j=64))

theorem table : (List.range 55).all (fun n => check (2*n+2)) = true := by
  decide +kernel

theorem cast (j n : ℕ) : (acc j n : Q) = partialSum 113 j n := by
  unfold partialSum
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    rw [acc,ZMod.natCast_mod,Nat.cast_add,ih,Nat.cast_pow,sum_Ico_succ_top (Nat.succ_pos n)]

theorem certify {j : ℕ} (ev : Even j) (lo : 0 < j) (hi : j < 112) :
    partialSum 113 j 16 + partialSum 113 j 48 ≠ 0 ∧
    (partialSum 113 j 16 + partialSum 113 j 32 - partialSum 113 j 48 = 0 → j=64) := by
  have ok := List.all_eq_true.mp table (j/2-1) (List.mem_range.mpr (by omega))
  have ej : 2*(j/2-1)+2 = j := by obtain ⟨d,e⟩ := ev; omega
  change check (2*(j/2-1)+2) = true at ok
  rw [ej,check] at ok
  simp only [decide_eq_true_eq] at ok
  rw [←cast,←cast,←cast,←Nat.cast_add,←Nat.cast_add,sub_eq_zero]
  constructor
  · intro eq
    apply ok.1
    rw [←ZMod.val_natCast,eq,ZMod.val_zero]
  · intro eq
    apply ok.2
    rw [←ZMod.val_natCast,←ZMod.val_natCast,eq]

#print axioms table
#print axioms certify

end Proofs.Beal.VariableOrbitTwinSevenMoments
