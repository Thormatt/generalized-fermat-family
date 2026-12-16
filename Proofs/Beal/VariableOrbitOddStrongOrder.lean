module

public import Proofs.Beal.VariableOrbitOddStrongLift
import Mathlib.Tactic

/-! # Exact order of the reduced ratio at a primitive divisor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitOddStrongLift (left lift)
variable {p r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] {a b : ℤ}

theorem order (odd : Odd p) (cop : IsCoprime a b)
    (div : (r:ℤ)∣a^p+b^p) (away : ¬(r:ℤ)∣a+b) :
    orderOf (-(a:ZMod r)/b) = p := by
  have d : (a:ZMod r)^p+b^p=0 := by
    simpa only [Int.cast_add,Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  have nd : (b:ZMod r) ≠ 0 := by
    intro z
    have h := left hr.out cop.symm (by rw [add_comm]; exact div : (r:ℤ) ∣ b^p+a^p)
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [Int.cast_pow,z,zero_pow hp.out.ne_zero]))
  apply orderOf_eq_prime
  · rw [div_pow,odd.neg_pow,eq_neg_of_add_eq_zero_left d,neg_neg,div_self (pow_ne_zero p nd)]
  intro e
  have sum : (a:ZMod r)+b=0 := by
    rw [div_eq_iff nd,one_mul] at e
    rw [←e,add_neg_cancel]
  exact away ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_add];exact sum))

#print axioms order

end
end Proofs.Beal.VariableOrbitOddStrongOrder
