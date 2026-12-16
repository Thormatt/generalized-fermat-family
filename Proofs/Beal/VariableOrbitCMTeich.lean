module

public import Proofs.Beal.VariableOrbitCMLine
public import Proofs.Beal.VariableOrbitCMLift
import Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # A multiplicative lift modulo the square of a prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMTeich
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open VariableOrbitCMLift (red value)

theorem power {q : ℕ} [Fact q.Prime] {a b : ℕ} (h : (a:ZMod q) = b) :
    (a:ZMod (q^2))^q = (b:ZMod (q^2))^q := by
  have dv : (q:ℤ) ∣ (a:ℤ)-b := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,h,sub_self]
  have lift := VariableSlope.lift_power dv
  rwa [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_pow,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero] at lift

def sectionHom (q : ℕ) [hq : Fact q.Prime] : (ZMod q)ˣ →* ZMod (q^2) where
  toFun x := ((x:ZMod q).val:ZMod (q^2))^q
  map_one' := by
    let _ : Fact (1<q) := ⟨hq.out.one_lt⟩
    rw [Units.val_one,ZMod.val_one,Nat.cast_one,one_pow]
  map_mul' x y := by
    rw [←mul_pow,←Nat.cast_mul]
    apply power
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Units.val_mul]

def lift (q : ℕ) [Fact q.Prime] : (ZMod q)ˣ →* (ZMod (q^2))ˣ :=
  (sectionHom q).toHomUnits

variable {q : ℕ} [Fact q.Prime]

theorem formula (x : (ZMod q)ˣ) :
    (lift q x : ZMod (q^2)) = ((x:ZMod q).val:ZMod (q^2))^q := rfl

theorem reduce (x : (ZMod q)ˣ) :
    red q (lift q x:ZMod (q^2)) = (x:ZMod q) := by
  rw [formula,map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card]

theorem zero {N : ℕ} [NeZero N] (t : (ZMod N)ˣ → ℤ)
    (χ : (ZMod N)ˣ →* (ZMod q)ˣ) (hz : VariableOrbitCMLine.zero t χ) :
    red q (value t ((lift q).comp χ)) = 0 := by
  simp only [value,map_sum,map_mul,map_intCast,MonoidHom.comp_apply,reduce]
  exact hz

#print axioms formula
#print axioms reduce
#print axioms zero

end
end Proofs.Beal.VariableOrbitCMTeich
