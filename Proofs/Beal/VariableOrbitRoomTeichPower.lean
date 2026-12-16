module

public import Proofs.Beal.VariableOrbitCMLine
import Proofs.Beal.VariableOrbitOddDepthLift
import Mathlib.Tactic

/-! # Prime-field characters lifted to arbitrary prime-power precision -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomTeichPower
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

/-- Reduction from precision (m+1) to the prime field. -/
abbrev red (q m : ℕ) : ZMod (q^(m+1)) →+* ZMod q :=
  ZMod.castHom (dvd_pow_self q (Nat.succ_ne_zero m)) (ZMod q)

theorem power {q : ℕ} (m : ℕ) {a b : ℕ} (h : (a:ZMod q) = b) :
    (a:ZMod (q^(m+1)))^(q^m) = (b:ZMod (q^(m+1)))^(q^m) := by
  have dv : (q:ℤ) ∣ (a:ℤ)-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      h, sub_self]
  have lift := VariableOrbitOddDepthLift.power q m dv
  rwa [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_pow,
    Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at lift

def sectionHom (q m : ℕ) [hq : Fact q.Prime] : (ZMod q)ˣ →* ZMod (q^(m+1)) where
  toFun x := ((x:ZMod q).val:ZMod (q^(m+1)))^(q^m)
  map_one' := by
    let _ : Fact (1<q) := ⟨hq.out.one_lt⟩
    rw [Units.val_one, ZMod.val_one, Nat.cast_one, one_pow]
  map_mul' x y := by
    rw [← mul_pow, ← Nat.cast_mul]
    apply power
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Units.val_mul]

def lift (q m : ℕ) [Fact q.Prime] : (ZMod q)ˣ →* (ZMod (q^(m+1)))ˣ :=
  (sectionHom q m).toHomUnits

variable {q : ℕ} [Fact q.Prime] (m : ℕ)

theorem formula (x : (ZMod q)ˣ) :
    (lift q m x : ZMod (q^(m+1))) = ((x:ZMod q).val:ZMod (q^(m+1)))^(q^m) := rfl

theorem reduce (x : (ZMod q)ˣ) :
    red q m (lift q m x:ZMod (q^(m+1))) = (x:ZMod q) := by
  rw [formula, map_pow, map_natCast, ZMod.natCast_zmod_val]
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

variable {N : ℕ} [NeZero N]
local notation "U" => (ZMod N)ˣ
local notation "R" => ZMod (q^(m+1))

def raw (t : U → ℤ) (ψ : U →* Rˣ) : R :=
  ∑ u, (t u:R) * (ψ u:R)

def value (t : U → ℤ) (χ : U →* (ZMod q)ˣ) : R :=
  raw m t ((lift q m).comp χ)

theorem sum (t : U → ℤ) (χ : U →* (ZMod q)ˣ) :
    value m t χ = ∑ u, (t u:R) * ((χ u:ZMod q).val:R)^(q^m) := rfl

theorem zero (t : U → ℤ) (χ : U →* (ZMod q)ˣ) (hz : VariableOrbitCMLine.zero t χ) :
    red q m (value m t χ) = 0 := by
  simp only [value, raw, map_sum, map_mul, map_intCast, MonoidHom.comp_apply, reduce]
  exact hz

#print axioms power
#print axioms formula
#print axioms reduce
#print axioms sum
#print axioms zero

end
end Proofs.Beal.VariableOrbitRoomTeichPower
