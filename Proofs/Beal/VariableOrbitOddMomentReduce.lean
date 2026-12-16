module

public import Proofs.Beal.VariableOrbitOddMomentFull
import Mathlib.Tactic

/-! # Finite labels for the tower cut without bounding the conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentReduce
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentRepeat
variable {q : ℕ} (P : ℕ → ZMod q) (s e : Bool) (A H a m : ℕ)
local notation "Q" => (q-1)
local notation "B" => (m*(q-1))

theorem first (pos : 1<q) :
    tower q P s e A H a m = tower q P s e (A%Q) H (a%B) m := by
  unfold tower
  refine sum_congr rfl fun h hh => sum_congr rfl fun b _ => ?_
  exact cell_mod pos P s e (mem_range.mp hh) (Nat.mod_modEq A Q).symm
    (Nat.mod_modEq a B).symm (Nat.ModEq.refl b)

theorem period (pos : 1<q) (full : block q P s e A a m=0) :
    tower q P s e A H a m = tower q P s e A (H%(q*m*Q)) a m := by
  have step (n k : ℕ) :
      tower q P s e A (n+q*B*k) a m = tower q P s e A n a m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←add_assoc,VariableOrbitOddMomentFull.shift pos,
        full,add_zero,ih]
  rw [mul_assoc q m Q]
  exact (congrArg (fun r => tower q P s e A r a m)
    (Nat.mod_add_div H (q*B)).symm).trans (step _ _)

theorem reduce (pos : 1<q) (full : block q P s e (A%Q) (a%B) m=0) :
    tower q P s e A H a m = tower q P s e (A%Q) (H%(q*m*Q)) (a%B) m :=
  (first P s e A H a m pos).trans (period P s e _ H _ m pos full)

#print axioms reduce

end
end Proofs.Beal.VariableOrbitOddMomentReduce
