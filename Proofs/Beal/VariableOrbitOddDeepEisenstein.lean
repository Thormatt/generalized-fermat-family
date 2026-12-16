module

public import Proofs.Beal.VariableOrbitSlopeQuotient
public import Proofs.Beal.VariableOrbitRayShiftScalar
import Mathlib.Tactic

/-! # The even half of the binomial expansion

The even and odd terms have equal sums for odd q, by reflection.
This gives an integer formula for the Fermat quotient of two.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepEisenstein
open Finset VariableOrbitRayShiftScalar
noncomputable section
set_option maxHeartbeats 900000
variable {q : ℕ} [hq : Fact q.Prime]

private theorem pairs (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) =
      (∑ i ∈ range n, f (2*i)) + (∑ i ∈ range n, f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ _ n,sum_range_succ _ n]
    omega

omit hq in
theorem even (odd : Odd q) : (∑ j ∈ range (q/2+1), q.choose (2*j))=2^(q-1) := by
  obtain ⟨k,hk⟩ := odd
  have e := Nat.sum_range_choose q
  have symm : (∑ j ∈ range (q/2+1), q.choose (2*j+1)) =
      ∑ j ∈ range (q/2+1), q.choose (2*j) := by
    rw [←sum_range_reflect (fun j => q.choose (2*j+1))]
    apply sum_congr rfl
    intro j hj
    have t := mem_range.mp hj
    change q.choose (2*(q/2+1-1-j)+1)=_
    rw [show 2*(q/2+1-1-j)+1=q-2*j by omega,
      Nat.choose_symm (by omega : 2*j≤q)]
  rw [show q+1=2*(q/2+1) by omega,pairs,symm] at e
  have v : (2:ℕ)^q=2^(q-1)*2 := by rw [←pow_succ,show q-1+1=q by omega]
  omega

theorem quotient (odd : Odd q) :
    fermat 2 q = ∑ j ∈ Ico 1 (q/2+1), q.choose (2*j)/q := by
  have e := even odd
  rw [←Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (by omega : 0<q/2+1),
    mul_zero,Nat.choose_zero_right] at e
  have part : q*(∑ j ∈ Ico 1 (q/2+1), q.choose (2*j)/q) =
      ∑ j ∈ Ico 1 (q/2+1), q.choose (2*j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨k,hk⟩ := odd
    obtain ⟨l,u⟩ := mem_Ico.mp hj
    exact Nat.mul_div_cancel' (hq.out.dvd_choose_self (by omega) (by omega))
  rw [fermat,←e,add_tsub_cancel_left,←part,Nat.mul_div_cancel_left _ hq.out.pos]

#print axioms even
#print axioms quotient

end
end Proofs.Beal.VariableOrbitOddDeepEisenstein
