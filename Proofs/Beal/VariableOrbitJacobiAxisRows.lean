module

public import Proofs.Beal.VariableOrbitJacobiAxisChecked
import Mathlib.Tactic

/-! # Checked exceptional lists for the axis test -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisRows
open VariableOrbitJacobiAxisChecked (check)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600

theorem row3 : check 3 [] := by decide +kernel

theorem row5 : check 5 [] := by decide +kernel

theorem row7 : check 7 [] := by decide +kernel

theorem row11 : check 11 [3] := by decide +kernel

theorem row13 : check 13 [] := by decide +kernel

theorem row17 : check 17 [] := by decide +kernel

theorem row19 : check 19 [] := by decide +kernel

theorem row23 : check 23 [] := by decide +kernel

theorem row29 : check 29 [] := by decide +kernel

theorem row31 : check 31 [] := by decide +kernel

theorem row37 : check 37 [] := by decide +kernel

theorem row41 : check 41 [] := by decide +kernel

theorem row43 : check 43 [] := by decide +kernel

theorem row47 : check 47 [] := by decide +kernel

theorem row53 : check 53 [] := by decide +kernel

theorem row59 : check 59 [3,389] := by decide +kernel

#print axioms row3
#print axioms row5
#print axioms row7
#print axioms row11
#print axioms row13
#print axioms row17
#print axioms row19
#print axioms row23
#print axioms row29
#print axioms row31
#print axioms row37
#print axioms row41
#print axioms row43
#print axioms row47
#print axioms row53
#print axioms row59

open VariableOrbitJacobiAxisTable (value)
open VariableOrbitJacobiCheck (all one)
open VariableOrbitRayTraceProfile (Axis)

def zero (p q d : ℕ) : Bool :=
  all (fun j => value p d (q%p) (j-1) % q == 0) p

theorem failure {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (ne : p≠q) (ord : orderOf (q:ZMod p)=d) (long : 1<d)
    (h : zero p q d) : ¬Axis p q d := by
  apply VariableOrbitJacobiAxisTest.invisible ne ord
  intro y
  have e := one h (Nat.succ_pos y.val) y.val_lt
  rw [Nat.succ_sub_one,beq_iff_eq,←ZMod.val_natCast (n:=p) q,
    VariableOrbitJacobiAxisTable.read ord long,ZMod.natCast_zmod_val] at e
  exact (VariableOrbitJacobiAxisFixed.detects ne ord y).mpr
    (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero e))

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 389) := ⟨by decide⟩

theorem at11 : ¬Axis 11 3 5 :=
  failure (by decide) (orderOf_eq_prime (by decide) (by decide)) (by decide) (by decide +kernel)

theorem at59small : ¬Axis 59 3 29 :=
  failure (by decide) (orderOf_eq_prime (by decide) (by decide)) (by decide) (by decide +kernel)

theorem at59large : ¬Axis 59 389 29 :=
  failure (by decide) (orderOf_eq_prime (by decide) (by decide)) (by decide) (by decide +kernel)

#print axioms failure
#print axioms at11
#print axioms at59small
#print axioms at59large
end
end Proofs.Beal.VariableOrbitJacobiAxisRows
