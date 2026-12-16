module

public import Proofs.Beal.VariableOrbitRoomIndexLift
import Mathlib.Tactic

/-! # Prime-field characters indexed by powers of the right component -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomIndexChar
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableAwayFields (Range)
open VariableOrbitCMWeightIndex (right)
open VariableOrbitCompositeProjection (spec)
open VariableOrbitCMKernel (kernel)
open VariableOrbitRoomTeichPower (value)
open VariableOrbitRoomIndexLift (at_index total)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
local notation "U" => (ZMod (p*q))ˣ
variable (h : Range p q)

def product (p q j : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (ZMod (p*q))ˣ →* (ZMod q)ˣ :=
  let ψ : (ZMod (p*q))ˣ →* ZMod q := {
    toFun u := (quadraticChar (ZMod p)
      (ZMod.unitsMap (dvd_mul_right p q) u:ZMod p):ℤ) *
      (ZMod.unitsMap (dvd_mul_left q p) u:ZMod q)^j
    map_one' := by simp
    map_mul' a b := by
      simp only [map_mul,Units.val_mul,Int.cast_mul,mul_pow]
      ring
  }
  ψ.toHomUnits

theorem formula (j : ℕ) (u : U) :
    (product p q j u:ZMod q) =
      (legendreSym p ((u:ZMod (p*q)).val:ℤ) : ZMod q) *
        ((u:ZMod (p*q)).val:ZMod q)^j := by
  change ((quadraticChar (ZMod p) (ZMod.unitsMap (dvd_mul_right p q) u:ZMod p):ℤ) : ZMod q) *
    (ZMod.unitsMap (dvd_mul_left q p) u:ZMod q)^j = _
  rw [ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.cast_eq_val,
    legendreSym, Int.cast_natCast]

theorem pure (j : ℕ) (v : (ZMod q)ˣ) : product p q j (right h v) = v^j := by
  apply Units.ext
  rw [formula, right,MonoidHom.coe_mk,OneHom.coe_mk, legendreSym, Int.cast_natCast,
    (spec h.ne.symm 1 v).1, (spec h.ne.symm 1 v).2, Units.val_one, map_one,
    Int.cast_one, one_mul, Units.val_pow_eq_pow_val]

theorem evaluation (m : ℕ) (oq : Odd q) (j : ℕ) :
    value m (kernel h) (product p q j) = total h m j :=
  at_index h m _ oq j (formula j)

#print axioms formula
#print axioms pure
#print axioms evaluation

end
end Proofs.Beal.VariableOrbitRoomIndexChar
