module

public import Proofs.Beal.VariableOrbitShiftRealLabel
public import Proofs.Beal.VariableOrbitProgressionConvolution
import Mathlib.Tactic

/-! # The two Chinese remainder coordinates of the mixed carry -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealGrid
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

open VariableOrbitShiftRealLabel (base cell mark)

def twice (odd : Odd q) : V := Units.mk0 (2:Q)
  (VariableOrbitProgressionConvolution.two_ne odd)

theorem twice_mul (odd : Odd q) (b : V) :
    ((twice odd*b:V):Q)=(b:Q)+b := by
  rw [Units.val_mul,twice,Units.val_mk0,two_mul]

theorem wrap {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x.val:ℤ)+y.val = (x+y).val + (n:ℤ)*(1-mark (x.val+y.val<n)) := by
  unfold mark
  split
  · rename_i lt
    rw [ZMod.val_add_of_lt lt,sub_self,mul_zero,add_zero,Nat.cast_add]
  · rename_i ge
    rw [sub_zero,mul_one,←Nat.cast_add,←Nat.cast_add,ZMod.val_add_val_of_le (not_lt.mp ge)]

variable (h : p≠q) {k l : (ZMod p)ˣ} (adj : (l:ZMod p)=(1:ZMod p)+k)
include adj

theorem base_add (i : U) : base h i + base h (k*i) = base h (l*i) := by
  apply (crt h).injective
  simp only [base,map_add,RingEquiv.apply_symm_apply,Units.val_mul,adj]
  exact Prod.ext (by simp only [Prod.fst_add,add_mul,one_mul]) (by simp)

theorem cell_add (odd : Odd q) (i : U) (b : V) :
    (cell h i b).val + (cell h (k*i) b).val = (cell h (l*i) (twice odd*b)).val := by
  apply (crt h).injective
  simp only [cell,map_add,VariableOrbitCompositeProjection.val,
    RingEquiv.apply_symm_apply,Units.val_mul,adj]
  apply Prod.ext
  · simp only [Prod.fst_add,add_mul,one_mul]
  · change (scale h:Q)*b + (scale h:Q)*b =
      (scale h:Q)*((twice odd:Q)*(b:Q))
    rw [twice,Units.val_mk0,two_mul,mul_add]

omit adj in
theorem cell_mul (k i : U) (b : V) :
    pair h (k,1) * cell h i b = cell h (k*i) b := by
  rw [cell,cell,←map_mul]
  exact congrArg (pair h) (Prod.ext rfl (one_mul _))

#print axioms wrap
#print axioms base_add
#print axioms cell_add
#print axioms cell_mul

end
end Proofs.Beal.VariableOrbitShiftRealGrid
