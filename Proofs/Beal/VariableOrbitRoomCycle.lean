module

public import Proofs.Beal.VariableOrbitRankArithmetic
import Mathlib.Tactic

/-! # The residue degree is coprime to the multiplicative group of the prime field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCycle
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankArithmetic (Preliminary)
variable {p q d : ℕ}

theorem coprime (degree : Odd d) (size : 2*d=p-1)
    (gcd : Nat.gcd (p-1) (q-1)=2) : d.Coprime (q-1) := by
  have dv : d.gcd (q-1) ∣ 2 := by
    rw [←gcd,←size]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (dvd_mul_left ..))
      (Nat.gcd_dvd_right ..)
  exact Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.eq_one_of_dvd_one (dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left ..) dv)
      (dvd_of_eq degree.coprime_two_right.gcd_eq_one)))

theorem cycle [Fact p.Prime] [Fact q.Prime] (a : Preliminary p q)
    (gcd : Nat.gcd (p-1) (q-1)=2) :
    0 < orderOf (q:ZMod p) ∧ (orderOf (q:ZMod p)).Coprime (q-1) := by
  refine ⟨?_,coprime a.degree a.size gcd⟩
  obtain ⟨k,hk⟩ := a.degree
  omega

#print axioms coprime
#print axioms cycle

end
end Proofs.Beal.VariableOrbitRoomCycle
