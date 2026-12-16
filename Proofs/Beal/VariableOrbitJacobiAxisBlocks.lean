module

public import Proofs.Beal.VariableOrbitJacobiAxisPeriod
import Mathlib.Tactic

/-! # Pairing the two ends of each full block of p consecutive squares -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisBlocks
open Finset
open VariableOrbitJacobiAxisPeriod (squares delta)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600

variable {p r : ℕ} [hp : Fact p.Prime]
local notation "P" => ZMod p

def tail (N r x : ℕ) : ℤ := if x<r then ((N:ℤ)+x)^2 else 0

theorem block (n : ℕ) (hr : r≤p) (x : P) :
    squares (n*p+r) x = squares (n*p) x+tail (n*p) r x.val := by
  rw [squares,sum_range_add,squares]
  congr 1
  have eq : (∑ i ∈ range r, if x=((n*p+i:ℕ):P) then ((n*p+i:ℕ):ℤ)^2 else 0) =
      ∑ i ∈ range r, if i=x.val then (((n*p:ℕ):ℤ)+i)^2 else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have e : x=((n*p+i:ℕ):P) ↔ i=x.val := by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,
        ←(ZMod.val_injective p).eq_iff,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hr),eq_comm]
    simp only [e]
    rw [Nat.cast_add]
  rw [eq,sum_ite_eq']
  simp only [tail,mem_range]

theorem full (n : ℕ) (x : P) :
    delta (n*p) x=(n:ℤ)^2*p*(((-x).val:ℤ)-x.val) := by
  induction n with
  | zero => simp [delta,squares]
  | succ n ih =>
    by_cases nx : x=0
    · simp [nx,delta]
    have e : ((-x).val:ℤ)=(p:ℤ)-x.val := by
      have : NeZero x := ⟨nx⟩
      rw [ZMod.val_neg_of_ne_zero x,Nat.cast_sub x.val_lt.le]
    rw [Nat.succ_mul,delta,block n le_rfl,block n le_rfl,tail,tail,
      ite_eq_left (-x).val_lt,ite_eq_left x.val_lt]
    rw [delta,e] at ih
    rw [e,Nat.cast_mul,Nat.cast_succ]
    linear_combination ih

theorem paired (n : ℕ) (hr : r≤p) (x : P) :
    delta (n*p+r) x=(n:ℤ)^2*p*(((-x).val:ℤ)-x.val)+
      (tail (n*p) r (-x).val-tail (n*p) r x.val) := by
  rw [delta,block n hr,block n hr,←full,delta]
  ring

#print axioms block
#print axioms full
#print axioms paired
end
end Proofs.Beal.VariableOrbitJacobiAxisBlocks
