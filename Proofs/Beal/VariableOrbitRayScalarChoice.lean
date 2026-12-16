module

public import Proofs.Beal.VariableSlope
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # A scalar residue class at any odd prime

Take the negative of the Fermat power of two modulo q². Its residue is
−1 modulo q, while its (q−1)-st power inverts that Fermat power.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayScalarChoice
noncomputable section
set_option maxHeartbeats 950000

def residue (q : ℕ) : ZMod (q^2) := -((2:ZMod (q^2))^(q-1))

variable {p q : ℕ} [hq : Fact q.Prime] (large : 2 < q)
    (eq : (p:ZMod (q^2)) = residue q)

include large

private theorem reduce : VariableSlope.red q (residue q) = -1 := by
  rw [residue,map_neg,map_pow,ZMod.pow_card_sub_one_eq_one (VariableSlope.two_red large)]

theorem unit : IsUnit (residue q) :=
  VariableSlope.unit (by rw [reduce large]; exact neg_ne_zero.mpr one_ne_zero)

theorem inverse : residue q ^ (q-1) * (2:ZMod (q^2))^(q-1) = 1 := by
  have odd := hq.out.odd_of_ne_two large.ne'
  have ev : Even (q-1) := by
    obtain ⟨n,e⟩ := odd
    exact ⟨n,by omega⟩
  rw [residue,ev.neg_pow,←pow_succ,Nat.sub_add_cancel hq.out.one_le,←pow_mul,
    mul_comm (q-1),pow_mul,VariableSlope.qth (VariableSlope.two_red large)]

include eq

theorem red : (p:ZMod q) = -1 := by
  rw [←map_natCast (VariableSlope.red q),eq,reduce large]

theorem away : ¬ q ∣ p := by
  rw [←ZMod.natCast_eq_zero_iff,red large eq]
  exact neg_ne_zero.mpr one_ne_zero

theorem coprime : q.Coprime (p-1) := by
  have pos : 0 < p := Nat.pos_of_ne_zero (fun e => away large eq (by rw [e]; exact dvd_zero _))
  apply hq.out.coprime_iff_not_dvd.mpr
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub pos,Nat.cast_one,red large eq]
  have two : (2:ZMod q) ≠ 0 := by
    simpa only [map_ofNat] using VariableSlope.two_red large
  intro zero
  exact two (by linear_combination -zero)

#print axioms unit
#print axioms inverse
#print axioms red
#print axioms coprime

end
end Proofs.Beal.VariableOrbitRayScalarChoice
