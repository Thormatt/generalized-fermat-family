module

public import Proofs.Beal.VariableOrbitProgressionOrder
import Mathlib.Tactic

/-! # The residue degree at any reciprocal safe prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeDegree
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] [hq : Fact q.Prime]
    (safe : p=2*r+1) (ro : Odd r) (large : q<p) (cls : (p:ZMod q)= -1) (odd : Odd q)

include safe cls odd

omit hp hr in
theorem half : (r:ZMod q)= -1 := by
  have ne : (2:ZMod q) ≠ 0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by
      obtain ⟨k,hk⟩ := odd
      have := hq.out.two_le;omega)
  apply mul_left_cancel₀ ne
  have h : (2:ZMod q)*r+1= -1 := by
    rw [safe,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one] at cls
    exact cls
  linear_combination h

include ro in
omit hp hr in
theorem size : q ≤ r := by
  have d : q ∣ r+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,
      half safe cls odd,neg_add_cancel]
  have low := Nat.le_of_dvd (Nat.succ_pos r) d
  obtain ⟨a,ha⟩ := odd
  obtain ⟨b,hb⟩ := ro
  omega

include ro large in
theorem degree : orderOf (q:ZMod p)=r := by
  have gt : 2<q := by obtain ⟨k,hk⟩ := odd;have := hq.out.two_le;omega
  have mod : p%4=3 := by obtain ⟨k,hk⟩ := ro;omega
  have od := VariableOrbitProgressionOrder.odd gt large mod cls
  have nz : (q:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hq.out.pos large)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [show p-1=2*r by omega] at d
  have f := (Nat.coprime_two_left.mpr od).symm.dvd_of_dvd_mul_left d
  apply (hr.out.eq_one_or_self_of_dvd _ f).resolve_left
  intro eq
  have e := congrArg ZMod.val (orderOf_eq_one_iff.mp eq)
  rw [ZMod.val_natCast_of_lt large,ZMod.val_one] at e
  omega

#print axioms half
#print axioms size
#print axioms degree

end
end Proofs.Beal.VariableOrbitSafeDegree
