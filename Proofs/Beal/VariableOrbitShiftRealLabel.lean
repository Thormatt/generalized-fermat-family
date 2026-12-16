module

public import Proofs.Beal.VariableOrbitUniversalCut
import Mathlib.Tactic

/-! # Lift inverse labels and isolate the wrap at the tame prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealLabel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt)
open VariableOrbitCompositeMixed (lower)
open VariableOrbitUniversalCut (scale label)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

def mark (s : Prop) [Decidable s] : ℤ := if s then 1 else 0

def hit (i : U) (b : V) : ℤ :=
  mark ((b:Q).val ≤ (label p q (i:P).val).val)

variable (h : p≠q)

/-- The Chinese remainder lift with second coordinate zero. -/
def base (i : U) := (crt h).symm ((i:P),0)

def cell (i : U) (b : V) := pair h (i,scale h*b)

theorem height (i : U) :
    (base h i).val = (i:P).val+p*(label p q (i:P).val).val := by
  let r := label p q (i:P).val
  have b : (i:P).val + p*r.val < p*q := by
    have bd := Nat.mul_le_mul_left p (show r.val+1 ≤ q from r.val_lt)
    rw [Nat.mul_add,Nat.mul_one] at bd
    have := (i:P).val_lt
    omega
  have eq : base h i = ((i:P).val + p*r.val : ℕ) := by
    apply (crt h).injective
    rw [base,(crt h).apply_symm_apply,map_natCast]
    apply Prod.ext
    · change (i:P) = ((i:P).val + p*r.val : ℕ)
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
        ZMod.natCast_zmod_val]
    · change (0:Q) = ((i:P).val + p*r.val : ℕ)
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
      unfold r
      rw [VariableOrbitUniversalCut.recover h,add_neg_cancel]
  rw [eq,ZMod.val_natCast,Nat.mod_eq_of_lt b]

theorem lift (i : U) (b : V) :
    ((cell h i b).val.val:ℤ) = (base h i).val - (p:ℤ)*(b:Q).val +
      (p:ℤ)*q*(1-hit i b) := by
  rw [cell,VariableOrbitUniversalCut.rep,height]
  have eq := VariableOrbitProgressionCut.carry (label p q (i:P).val) (b:Q)
  unfold hit mark
  split <;> rename_i hlt
  · rw [ite_eq_left hlt,add_zero] at eq
    have e := congrArg (Nat.cast : ℕ → ℤ) eq
    push_cast at *
    linear_combination (p:ℤ)*e
  · rw [ite_eq_right hlt] at eq
    have e := congrArg (Nat.cast : ℕ → ℤ) eq
    push_cast at *
    linear_combination (p:ℤ)*e

#print axioms height
#print axioms lift

end
end Proofs.Beal.VariableOrbitShiftRealLabel
