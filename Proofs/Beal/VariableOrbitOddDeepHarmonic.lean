module

public import Proofs.Beal.VariableOrbitOddDeepDigit
import Mathlib.Tactic

/-! # The harmonic obstruction and the vanishing lower moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepHarmonic
open Finset
noncomputable section
set_option maxHeartbeats 1000000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q
open VariableOrbitOddDeepDigit
/-- The inverse-cubic moment of j ↦ (j^q−j)/q, with a zero term at j=0. -/
def Harmonic (q : ℕ) [Fact q.Prime] : ZMod q :=
  ∑ j : ZMod q, digit j * (j⁻¹)^3

theorem power (hl : 3<q) (i : ℕ) (le : i≤3) : (∑ j : F, j^i) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]
  obtain ⟨n,hn⟩ := hq.out.odd_of_ne_two (by omega)
  omega

theorem inverse (hl : 3<q) (i : ℕ) (le : i≤3) : (∑ j : F, (j⁻¹)^i) = 0 := by
  rw [←power hl i le]
  exact Equiv.sum_comp (Equiv.inv F) (fun j => j^i)

theorem reflected (hl : 3<q) : (∑ j : F, digit j * j^2) = 0 := by
  let f := fun j : F => digit j * j^2
  have eq (j : F) : f j + f (-j) = -(j^2) := by
    unfold f
    by_cases z : j=0
    · simp [z]
    rw [neg_sq,←add_mul, reflect hl z,neg_one_mul]
  have s := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => eq j)
  have a : (∑ j, f (-j)) = ∑ j, f j := Equiv.sum_comp (Equiv.neg F) f
  rw [sum_add_distrib, a, ←two_mul,sum_neg_distrib,power hl 2 (by decide), neg_zero] at s
  exact (mul_eq_zero.mp s).resolve_left (by
    have nz : (↑(2:ℕ) : F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using nz)

#print axioms reflected
#print axioms inverse

end
end Proofs.Beal.VariableOrbitOddDeepHarmonic
