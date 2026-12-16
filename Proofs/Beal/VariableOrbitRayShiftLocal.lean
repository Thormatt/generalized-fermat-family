module

public import Proofs.Beal.VariableOrbitRayShiftDouble
public import Proofs.Beal.VariableOrbitRaySlopeMod
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Split Witt shifts by integer Fermat quotients

On the prime residue field Witt Frobenius is the identity. Thus the
digit on x is the high digit of x−x^q modulo q² divided by x modulo q.
The sign is the negative of the usual Fermat quotient on units.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftLocal
open VariableWitt VariableCharacter VariableCusp VariableSplitWitt
open VariableOrbitRayShiftDigit VariableOrbitRayShiftDouble
open VariableOrbitRaySlopeChart (red)
open VariableOrbitRaySlopeLift (high chart)
open VariableOrbitRaySlopeNat (Spec)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)
local notation "π" => ρ q (ZMod q)
local notation "μ" => WittVector.toZModPow q 2

def digit (q : ℕ) [Fact q.Prime] (pow : ℕ → ℕ) (a : ZMod (q^2)) : ZMod q :=
  high q (a - (pow a.val : ZMod (q^2))) / red q a

def basic (q : ℕ) [Fact q.Prime] (pow : ℕ → ℕ) (w : ZMod q) : ZMod q :=
  digit q pow (1 - (pow w.val : ZMod (q^2)))

def evaluate (p q : ℕ) [Fact q.Prime] (pow : ℕ → ℕ) (br : Branch) (w : ZMod q) :
    ZMod q :=
  let a := basic q pow w
  let b := basic q pow (w^2)
  if br = .axis then b - a else b - 2*a + (constant p q br:ZMod q)*digit q pow p

theorem residue (x : W q (ZMod q)) : red q (μ x) = π x := by
  let n := (π x).val
  have e : (n:Q) = π x := ZMod.natCast_zmod_val _
  have a : π (x-(n:W q (ZMod q))) = 0 := by rw [map_sub,map_natCast,e,sub_self]
  obtain ⟨y,hy⟩ := (kernel q _ _).mp a
  have b := congrArg ((red q).comp μ) hy
  rw [RingHom.comp_apply,map_sub,map_natCast,map_sub,map_natCast,e,RingHom.comp_apply,
    map_mul,map_natCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul,sub_eq_zero] at b
  exact b

theorem high_mul (x : R) : high q ((q:R)*x) = red q x := by
  have e := VariableOrbitRaySlopeLift.split ((q:R)*x)
  rw [chart,map_mul,map_natCast,ZMod.natCast_self,zero_mul,ZMod.val_zero,Nat.cast_zero,
    zero_add] at e
  have a : (q:R)*(x - ((high q ((q:R)*x)).val:R)) = 0 := by
    rw [mul_sub,sub_eq_zero]
    exact e
  have b : red q (x - ((high q ((q:R)*x)).val:R)) = 0 := VariableSlope.red_zero.mp a
  rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at b
  exact b.symm

variable {pow : ℕ → ℕ} (ok : Spec q pow)
include ok

theorem derivative (x : W q (ZMod q)) : D x = digit q pow (μ x) := by
  have e := spec x
  have fixed : WittVector.map (frobenius (ZMod q) q) x = x := by
    ext n
    exact ZMod.pow_card _
  rw [fixed] at e
  rw [D,ZMod.pow_card,digit,ok,ZMod.natCast_zmod_val,←map_pow,←map_sub,e,
    map_mul,map_natCast,high_mul,residue,residue]

theorem lifted (w : Q) : μ (liftRoot q w) = (pow w.val:R) := by
  have e : μ (liftRoot q w)^q = μ (liftRoot q w) := by
    rw [←map_pow,←liftRoot_pow,ZMod.pow_card]
  rw [ok,←e]
  apply VariableSlope.pow_eq
  change red q (μ (liftRoot q w)) = red q (w.val:R)
  rw [residue,residue_liftRoot,map_natCast,ZMod.natCast_zmod_val]

theorem basic_eq (w : Q) : d q w = basic q pow w := by
  rw [d_eq,derivative ok,map_sub,map_one,lifted ok,basic]

theorem formula {p : ℕ} [Fact p.Prime] {w : ZMod q} (h : VariableAwayFields.Range p q)
    (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    shift q (π (disk h br odd hw).E) = evaluate p q pow br w := by
  unfold evaluate
  by_cases e : br = .axis
  · subst br
    rw [ite_eq_left rfl,axis h odd hw,basic_eq ok,basic_eq ok]
  rw [ite_eq_right e,infinity h odd hw br e,basic_eq ok,basic_eq ok,derivative ok,map_natCast]

theorem visible {p : ℕ} [Fact p.Prime] {w : ZMod q} (h : VariableAwayFields.Range p q)
    (br : Branch) (odd : Odd q) (hw : IsPrimitiveRoot w p) :
    Shift h br odd hw ↔ evaluate p q pow br w ≠ 0 := by
  rw [Shift,formula ok]

#print axioms derivative
#print axioms lifted
#print axioms formula
#print axioms visible

end
end Proofs.Beal.VariableOrbitRayShiftLocal
