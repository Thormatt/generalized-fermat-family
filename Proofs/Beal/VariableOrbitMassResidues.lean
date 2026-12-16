module

public import Proofs.Beal.VariableOrbitMassOrders
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! # Few residue classes of small multiplicative order for a large exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassResidues
noncomputable section

open Finset
open scoped Classical

def low (t n : ℕ) [NeZero n] : Finset (ZMod n) :=
  (univ.filter fun u : (ZMod n)ˣ => t^8 * orderOf u < n).image Units.val

variable {t n : ℕ} [NeZero n]

theorem mem {q : ℕ} (cop : q.Coprime n) (small : t^8 * orderOf (q : ZMod n) < n) :
    (q : ZMod n) ∈ low t n := by
  let u := ZMod.unitOfCoprime q cop
  have eq : (u : ZMod n) = q := ZMod.coe_unitOfCoprime q cop
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,by rwa [← orderOf_units,eq]⟩,eq⟩

theorem exponent (n : ℕ) [NeZero n] : Monoid.exponent (ZMod n)ˣ ≤ n := by
  have le := Nat.le_of_dvd (Fintype.card_pos (α := (ZMod n)ˣ)) Group.exponent_dvd_card
  rw [ZMod.card_units_eq_totient] at le
  exact le.trans (Nat.totient_le _)

theorem bound (pos : 0<t) (large : n ≤ t * Monoid.exponent (ZMod n)ˣ)
    (few : (Monoid.exponent (ZMod n)ˣ).divisors.card ≤ t) : t^6 * (low t n).card ≤ n := by
  let e := Monoid.exponent (ZMod n)ˣ
  have ep : 0<e := NeZero.pos _
  have bound := VariableOrbitMassOrders.bound (ZMod n)ˣ (t^8) n
  rw [ZMod.card_units_eq_totient] at bound
  apply Nat.le_of_mul_le_mul_right _ (show 0<t^2*e by positivity)
  calc
    _ = t^8 * (low t n).card * e := by ring
    _ ≤ t^8 * #{x : (ZMod n)ˣ | t^8 * orderOf x < n} * e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le)
    _ ≤ e.divisors.card * n * n := bound.trans (Nat.mul_le_mul_left _ (Nat.totient_le _))
    _ ≤ t * n * (t * e) := Nat.mul_le_mul (Nat.mul_le_mul_right _ few) large
    _ = n * (t^2 * e) := by ring

#print axioms mem
#print axioms exponent
#print axioms bound

end
end Proofs.Beal.VariableOrbitMassResidues
