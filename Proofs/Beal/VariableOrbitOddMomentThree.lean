module

public import Proofs.Beal.VariableOrbitOddMomentGuide
public import Proofs.Beal.VariableOrbitOddMomentBlock
import Mathlib.Tactic

/-! # The full slope on the progression five modulo six -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentThree
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddMoment (ZeroDigit)
open VariableOrbitOddMomentCarry (row span)
open VariableOrbitOddMomentFloor (first)
open VariableOrbitOddMomentGuide (Regular)
open VariableOrbitOddReady (Cross)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem table : ∀ l d : ZMod 3, l ≠ 0 → l ≠ 1 →
    first (row 5 l d) 4 = 0 → ZeroDigit l d := by
  unfold ZeroDigit
  decide +kernel

variable {p : ℕ} [hp : Fact p.Prime]

theorem regular (res : p%6=5) : Regular p 3 := by
  intro l d nl hl t
  have z := VariableOrbitOddMomentBlock.initial nl hl t
  have rem : (p-1)%6=4 := by omega
  rw [show span 3 = 6 from rfl,res,rem] at z
  exact table l d nl hl z

theorem slope (res : p%6=5) : Cross p 3 := by
  refine VariableOrbitOddMomentGuide.slope (by omega) (by decide) ?_ (regular res)
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_one] at e
  omega

#print axioms table
#print axioms regular
#print axioms slope

end
end Proofs.Beal.VariableOrbitOddMomentThree
