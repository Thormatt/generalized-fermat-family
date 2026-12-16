module

public import Proofs.Beal.VariableOrbitOddDeepScalar
import Mathlib.Tactic

/-! # The unavoidable scalar obstruction at the right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepNecessary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableSlope (ScalarTests)
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitUniversalScalar (expansion vanish)
variable {p q : ℕ} [hq : Fact q.Prime]

theorem necessary (hl : 3<q) (s : ScalarTests p q) : (fermat 2 q:ZMod q)≠0 := by
  intro h
  have odd := hq.out.odd_of_ne_two (by omega)
  have eq : (2:ZMod (q^2))^(q-1)=1 := by
    rw [←show ((2:ℕ):ZMod (q^2))=2 from Nat.cast_two,
      expansion (Nat.coprime_two_left.mpr odd) (by decide),vanish]
    exact h
  apply s.diagonal
  rw [pow_right_comm,eq,one_pow]

#print axioms necessary

end
end Proofs.Beal.VariableOrbitOddDeepNecessary
