module

public import Proofs.Beal.VariableOrbitShiftRealGrid
import Mathlib.Tactic

/-! # The mixed lower interval as three initial intervals and two corrections -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealCarry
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

open VariableOrbitShiftRealLabel (base cell mark hit)
open VariableOrbitShiftRealGrid (twice wrap)

def half (b : V) : ℤ := mark ((b:Q).val+(b:Q).val<q)

variable (h : p≠q)

def fixed (k i : U) : ℤ := mark ((base h i).val+(base h (k*i)).val<p*q)

private theorem congr_mark {A B : Prop} [Decidable A] [Decidable B] (e : A ↔ B) :
    mark A = mark B := by simp only [mark,e]

theorem split (odd : Odd q) {k l : U} (adj : (l:P)=1+k) (i : U) (b : V) :
    mark (cell h i b ∈ lower (pair h (k,1))) =
      hit i b + hit (k*i) b - hit (l*i) (twice odd*b) + fixed h k i - half b := by
  have top := wrap (cell h i b).val (cell h (k*i) b).val
  have bot := wrap (base h i) (base h (k*i))
  have mid := wrap (b:Q) b
  rw [VariableOrbitShiftRealGrid.cell_add h adj odd] at top
  rw [VariableOrbitShiftRealGrid.base_add h adj] at bot
  rw [←VariableOrbitShiftRealGrid.twice_mul odd] at mid
  rw [congr_mark (VariableOrbitCompositeMixed.mem _ _),VariableOrbitShiftRealGrid.cell_mul]
  unfold fixed half
  apply mul_left_cancel₀ (show (p:ℤ)*q≠0 from mul_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (Nat.cast_ne_zero.mpr hq.out.ne_zero))
  simp only [Nat.cast_mul] at top bot
  linear_combination top - bot + (p:ℤ)*mid -
    VariableOrbitShiftRealLabel.lift h i b - VariableOrbitShiftRealLabel.lift h (k*i) b +
    VariableOrbitShiftRealLabel.lift h (l*i) (twice odd*b)

#print axioms split

end
end Proofs.Beal.VariableOrbitShiftRealCarry
