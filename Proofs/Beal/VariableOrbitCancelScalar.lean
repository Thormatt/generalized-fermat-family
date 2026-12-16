module

public import Proofs.Beal.VariableOrbitCancelBase
import Mathlib.Tactic

/-! # Eliminating the scalar by evaluating twice -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelScalar

open Polynomial
open VariableCusp (Branch)
open VariableOrbitUniversalShift (row)
open VariableOrbitCancelBase (cross value)

/-- No nonvanishing condition on either denominator is needed. -/
theorem zero {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [Algebra (ZMod q) K] {w : K} {br : Branch}
    (x : aeval (w^a) (row p q br) = 0) (y : aeval (w^b) (row p q br) = 0) :
    aeval w (cross q br a b) = 0 := by
  rw [value] at x y
  rw [cross,map_sub,map_mul,map_mul,eq_neg_of_add_eq_zero_left x,eq_neg_of_add_eq_zero_left y]
  ring

#print axioms zero

end Proofs.Beal.VariableOrbitCancelScalar
