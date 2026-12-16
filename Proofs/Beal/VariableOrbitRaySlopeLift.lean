module

public import Proofs.Beal.VariableOrbitRaySlopeChart
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic.Ring

/-! # Exact linearization at the second residue digit

For a slope t+qk the powers of both quadratic factors depend only on t.
The derivative of the remaining factors gives a single linear equation in k.
No division by either factor is used.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySlopeLift
open VariableOrbitRaySlopeChart

def chart (q : ℕ) (t k : ZMod q) : ZMod (q^2) := t.val + (q : ZMod (q^2))*k.val

def high (q : ℕ) (z : ZMod (q^2)) : ZMod q := ((z.val / q : ℕ) : ZMod q)

def lin {R : Type*} [CommRing R] (x y a : R) : R := (a+x)*(1+a*y)
def der {R : Type*} [CommRing R] (x y a : R) : R := 1+x*y+2*a*y

def difference (q : ℕ) (x y a : ZMod (q^2)) : ZMod (q^2) :=
  lin x y a ^ q * lin y x a - lin y x a ^ q * lin x y a

def offset (q : ℕ) (x y : ZMod (q^2)) (t : ZMod q) : ZMod q :=
  high q (difference q x y t.val)

def slope (q : ℕ) (x y : ZMod (q^2)) (t : ZMod q) : ZMod q :=
  let u := red q x
  let v := red q y
  lin u v t * der v u t - lin v u t * der u v t

variable {q : ℕ} [hq : Fact q.Prime]

theorem split (z : ZMod (q^2)) : z = chart q (red q z) (high q z) := by
  have e : (red q z).val = z.val % q := by
    rw [← ZMod.val_natCast, ← map_natCast (red q), ZMod.natCast_zmod_val]
  have lt : z.val / q < q :=
    (Nat.div_lt_iff_lt_mul hq.out.pos).mpr (by simpa only [sq] using z.val_lt)
  rw [chart, high, e, ZMod.val_natCast_of_lt lt, ← Nat.cast_mul, ← Nat.cast_add,
      Nat.mod_add_div, ZMod.natCast_zmod_val]

omit hq in
private theorem expanded (x y a b : ZMod (q^2)) :
    lin x y (a+(q : ZMod (q^2))*b) = lin x y a + (q : ZMod (q^2))*b*der x y a := by
  have sq0 : (q : ZMod (q^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  calc
    _ = lin x y a + (q : ZMod (q^2))*b*der x y a + (q : ZMod (q^2))^2*b^2*y := by
      unfold lin der
      ring
    _ = _ := by rw [sq0, zero_mul, zero_mul, add_zero]

private theorem lifted (x y a b : ZMod (q^2)) : lin x y (a+(q : ZMod (q^2))*b) ^ q = lin x y a ^ q := by
  apply VariableSlope.pow_eq
  change red q _ = red q _
  rw [expanded,map_add,map_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_mul,add_zero]

private theorem step (x y a b : ZMod (q^2)) :
    difference q x y (a+(q : ZMod (q^2))*b) = difference q x y a +
      (q : ZMod (q^2)) * ((lin x y a ^ q * der y x a - lin y x a ^ q * der x y a)*b) := by
  unfold difference
  rw [lifted, lifted, expanded, expanded]
  ring

private theorem low (x y a : ZMod (q^2)) : red q (difference q x y a) = 0 := by
  rw [difference,map_sub,map_mul,map_mul,map_pow,map_pow,ZMod.pow_card,ZMod.pow_card,
    mul_comm,sub_self]

theorem linear (x y : ZMod (q^2)) (t k : ZMod q) :
    Row q x y (chart q t k) 1 ↔ offset q x y t + slope q x y t*k = 0 := by
  have row : ∀ z : ZMod (q^2), Row q x y z 1 ↔ difference q x y z = 0 := by
    intro z
    dsimp only [Row,difference,lin]
    rw [one_mul,one_mul,mul_comm (1+z*x),sub_eq_zero]
  have e := split (difference q x y t.val)
  rw [low,chart,ZMod.val_zero,Nat.cast_zero,zero_add] at e
  have cancel : ∀ r : ZMod (q^2), (q : ZMod (q^2))*r = 0 ↔ red q r = 0 :=
    fun _ => VariableSlope.red_zero
  rw [row,chart,step,e,← mul_add,cancel]
  simp only [offset, slope, lin, der, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card]

end Proofs.Beal.VariableOrbitRaySlopeLift

#print axioms Proofs.Beal.VariableOrbitRaySlopeLift.split
#print axioms Proofs.Beal.VariableOrbitRaySlopeLift.linear
