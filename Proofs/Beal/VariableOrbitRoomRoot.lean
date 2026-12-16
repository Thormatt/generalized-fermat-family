module

public import Proofs.Beal.VariableAwayFields
public import Proofs.Beal.VariableOrbitUnits
import Mathlib.Tactic

/-! # Evaluating a polynomial at the product of the chosen prime-order roots -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRoot
noncomputable section
set_option maxHeartbeats 800000

open Polynomial VariableOrbitUnits
open VariableAwayFields (Range z xi)

def index (p q : ℕ) : ℕ := (((p+q : ℕ) : ZMod (p*q))⁻¹).val

def twist (p q : ℕ) (F : ℤ[X]) : ℤ[X] := F.comp (X ^ index p q)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "L" => E (p*q)

theorem inverse (h : Range p q) : (p+q)*index p q ≡ 1 [MOD p*q] := by
  have co := (Nat.coprime_primes hp.out hq.out).mpr h.ne.symm
  have unit : (p+q).Coprime (p*q) := Nat.Coprime.mul_right
    (Nat.coprime_self_add_left.mpr co.symm) (Nat.coprime_add_self_left.mpr co)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,index,ZMod.natCast_zmod_val,Nat.cast_one]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr unit)

theorem root (h : Range p q) :
    (z L h * xi L h) ^ index p q = generator (p*q) := by
  change (generator (p*q) ^ q * generator (p*q) ^ p) ^ index p q = _
  rw [←pow_add,Nat.add_comm q p,←pow_mul,
    pow_eq_pow_of_modEq (inverse h) (generator_primitive (p*q)).pow_eq_one,pow_one]

theorem value (h : Range p q) (F : ℤ[X]) :
    aeval (z L h * xi L h) (twist p q F) = aeval (generator (p*q)) F := by
  rw [twist,aeval_comp,map_pow,aeval_X,root h]

#print axioms inverse
#print axioms root
#print axioms value

end
end Proofs.Beal.VariableOrbitRoomRoot
