module

public import Proofs.Beal.VariableOrbitRayScalarChoice
import Mathlib.Tactic

/-! # All three scalar conditions in a single progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayScalarTests
open VariableOrbitRayScalarChoice
open VariableSlope (ScalarTests)
noncomputable section
set_option maxHeartbeats 950000

variable {p q : ℕ} [hq : Fact q.Prime] (large : 2 < q)
    (nw : (2:ZMod (q^2))^(q-1) ≠ 1) (eq : (p:ZMod (q^2)) = residue q)

include large eq

theorem axis : (p:ZMod (q^2))^(q-1)*(2:ZMod (q^2))^(q-1) = 1 := by
  rw [eq,VariableOrbitRayScalarChoice.inverse large]

theorem ramified :
    ((2:ZMod (q^2))^(p-1)*(p:ZMod (q^2))^p)^(q-1) * (2:ZMod (q^2))^(q-1) = 1 := by
  have pos : 0 < p := Nat.pos_of_ne_zero (fun e => away large eq (by rw [e]; exact dvd_zero _))
  rw [mul_pow,pow_right_comm (2:ZMod (q^2)) (p-1),pow_right_comm (p:ZMod (q^2)) p,
    mul_comm (_^(p-1)),mul_assoc,←pow_succ,Nat.sub_add_cancel pos,←mul_pow,axis large eq,
    one_pow]

include nw

theorem tests : ScalarTests p q := by
  apply ScalarTests.of_nonwieferich large (away large eq)
    (hq.out.coprime_iff_not_dvd.mp (coprime large eq)) nw
  · intro e
    have a := axis large eq
    rw [e,one_mul] at a
    exact nw a
  · intro e
    have a := ramified large eq
    rw [e,one_mul] at a
    exact nw a

#print axioms axis
#print axioms ramified
#print axioms tests

end
end Proofs.Beal.VariableOrbitRayScalarTests
