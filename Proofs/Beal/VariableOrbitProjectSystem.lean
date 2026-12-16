module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! # Clearing the auxiliary interpolation equations

The identities apply directly in the quotient by the polynomial with
one repeated root. No cancellation of the uniformizer is required.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSystem
open Finset
noncomputable section

variable {g : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The second interpolation row, before subtracting the modulus correction. -/
def row (V H : R) (A B : Fin (g+1) → R) : R :=
  ∑ l : Fin (g+1), V^(2*l.val) * H^(g+1-l.val) * (A l + V*B l)

/-- Value of the auxiliary section at a point with parameter V. -/
def value (π r V G : R) (A B : Fin (g+1) → R) : R :=
  G^(g+1) + r * ∑ l : Fin (g+1), π^(g+1-l.val) * G^l.val * (A l + V*B l)

theorem map_row (e : R →+* S) (V H : R) (A B : Fin (g+1) → R) :
    e (row V H A B) = row (e V) (e H) (e ∘ A) (e ∘ B) := by
  simp only [row,map_sum,map_mul,map_add,map_pow,Function.comp_apply]

theorem map_value (e : R →+* S) (π r V G : R) (A B : Fin (g+1) → R) :
    e (value π r V G A B) = value (e π) (e r) (e V) (e G) (e ∘ A) (e ∘ B) := by
  simp only [value,map_sum,map_mul,map_add,map_pow,Function.comp_apply]

/-- Clearing H to the same exponent in the leading term and every correction. -/
theorem clear {π V G H : R} (r : R) (A B : Fin (g+1) → R) (curve : G*H = π*V^2) :
    H^(g+1) * value π r V G A B = π^(g+1) * (V^(2*g+2) + r*row V H A B) := by
  have powers (n : ℕ) : H^n*G^n = π^n*V^(2*n) := by
    rw [←mul_pow,mul_comm H,curve,mul_pow,pow_mul]
  rw [value,row,mul_add,mul_add (π^(g+1)),powers,show 2*(g+1)=2*g+2 by omega]
  congr 1
  rw [mul_sum,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have add : g+1 = g+1-l.val+l.val := (Nat.sub_add_cancel (Nat.le_of_lt l.isLt)).symm
  have hp : H^(g+1) = H^(g+1-l.val)*H^l.val := by rw [←pow_add,←add]
  have pp : π^(g+1) = π^(g+1-l.val)*π^l.val := by rw [←pow_add,←add]
  rw [hp,pp]
  linear_combination H^(g+1-l.val)*π^(g+1-l.val)*r*(A l + V*B l) * powers l.val

theorem vanish {π r V G H M : R} {A B : Fin (g+1) → R}
    (curve : G*H = π*V^2) (second : row V H A B = M)
    (eq : V^(2*g+2) + r*M = 0) (unit : IsUnit H) :
    value π r V G A B = 0 := by
  apply (unit.pow (g+1)).mul_left_cancel
  rw [clear r A B curve,second,eq,mul_zero,mul_zero]

theorem divides {π r V G H M L : R} {A B : Fin (g+1) → R}
    (curve : L ∣ G*H - π*V^2) (second : L ∣ row V H A B - M)
    (eq : L = V^(2*g+2) + r*M) (unit : IsCoprime L H) :
    L ∣ value π r V G A B := by
  let e := Ideal.Quotient.mk (Ideal.span {L})
  have zero (x : R) : e x = 0 ↔ L ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have le : e L = 0 := (zero L).mpr dvd_rfl
  rw [← zero,map_value]
  rw [←zero,map_sub,map_mul,map_mul,map_pow,sub_eq_zero] at curve
  rw [←zero,map_sub,map_row,sub_eq_zero] at second
  have hu := unit.map e
  rw [le,isCoprime_zero_left] at hu
  apply vanish curve second _ hu
  simpa only [map_add,map_pow,map_mul] using (congrArg e eq.symm).trans le

#print axioms map_row
#print axioms map_value
#print axioms clear
#print axioms vanish
#print axioms divides
end
end Proofs.Beal.VariableOrbitProjectSystem
