module

public import Proofs.Beal.VariableOrbitJacobiInterface
import Mathlib.Tactic

/-! # Index the lower half of the units by consecutive positive integers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiHalf
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open NumberField VariableClassAction
open VariableOrbitRaySlopeCharacter (aut root)
variable {p q : ℕ} [hp : Fact p.Prime]
local notation "U" => (ZMod p)ˣ

open VariableOrbitJacobiInterface
theorem sum (f : ℕ → ℕ) :
    (∑ i ∈ half p, f (i:ZMod p).val) = ∑ k ∈ range ((p-1)/2), f (k+1) := by
  symm
  let a (i : ℕ) (hi : i ∈ range ((p-1)/2)) : U :=
    Units.mk0 ((i+1:ℕ):ZMod p) (by
      have : i < (p-1)/2 := mem_range.mp hi
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have val (i) (hi : i ∈ range ((p-1)/2)) : (a i hi:ZMod p).val=i+1 := by
    change ((↑(i+1:ℕ):ZMod p).val)=_
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by have := mem_range.mp hi;omega)]
  apply sum_bij a
  · intro i hi
    rw [mem,val i hi]
    have := mem_range.mp hi
    omega
  · intro i hi j hj eq
    have e := congrArg (fun u : U => (u:ZMod p).val) eq
    simpa only [val,Nat.add_left_inj] using e
  · intro j hj
    have pos := ZMod.val_pos.mpr (Units.ne_zero j)
    have hh := (mem j).mp hj
    have inr : (j:ZMod p).val-1 ∈ range ((p-1)/2) := mem_range.mpr (by omega)
    refine ⟨_,inr,Units.ext (ZMod.val_injective p ?_)⟩
    rw [val _ inr]
    omega
  · intro i hi
    rw [val i hi]

#print axioms sum

end
end Proofs.Beal.VariableOrbitJacobiHalf
