module

public import Proofs.Beal.VariableOrbitOddDeepEisenstein
import Mathlib.Tactic

/-! # Half harmonic sum and the base-two Fermat quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepTwo
open Finset VariableOrbitRayShiftScalar
noncomputable section
set_option maxHeartbeats 900000
variable {q : ℕ} [hq : Fact q.Prime]

theorem formula (odd : Odd q) :
    (fermat 2 q:ZMod q)= -(2:ZMod q)⁻¹ * ∑ i ∈ Ico 1 (q/2+1), (i:ZMod q)⁻¹ := by
  rw [VariableOrbitOddDeepEisenstein.quotient odd,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  obtain ⟨k,hk⟩ := odd
  rw [VariableOrbitSlopeQuotient.signed (by omega : 0<2*i) (by omega),
    pow_mul,neg_sq,one_pow,one_pow,Nat.cast_mul,Nat.cast_two,div_eq_mul_inv,mul_inv]
  ring

theorem vanish (hl : 3<q) (zero : (∑ i ∈ Ico 1 (q/2+1), (i:ZMod q)⁻¹)=0) :
    (fermat 2 q:ZMod q)=0 := by
  rw [formula (hq.out.odd_of_ne_two (by omega)),zero,mul_zero]

#print axioms formula
#print axioms vanish

end
end Proofs.Beal.VariableOrbitOddDeepTwo
