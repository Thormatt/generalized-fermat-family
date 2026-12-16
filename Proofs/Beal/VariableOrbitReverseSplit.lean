module

public import Proofs.Beal.VariableOrbitJacobiAxisDivide
import Mathlib.Tactic

/-! # The value at one in the split class for any conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseSplit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobiAxisFold (score)
open VariableOrbitJacobiAxisNumerator (formula)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem value (large : 2<p) (cls : (q:P)=1) :
    (p:Q) * score q 1 (1:P) = (p:Q)-2 := by
  have per : IsPrimitiveRoot (q:P) 1 := IsPrimitiveRoot.iff_orderOf.mpr (by rw [cls,orderOf_one])
  rw [formula per,cls,VariableOrbitJacobiAxisDivide.first large]
  push_cast
  rfl

theorem visible (large : 2<p) (lt : p<q) (cls : (q:P)=1) :
    score q (orderOf (q:P)) (1:P) ≠ 0 := by
  have nz : (p:Q)-2≠0 := by
    rw [←Nat.cast_two,←Nat.cast_sub large.le,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [cls,orderOf_one]
  intro e
  exact nz (by rw [← value large cls,e,mul_zero])

#print axioms value
#print axioms visible

end
end Proofs.Beal.VariableOrbitReverseSplit
