module

public import Proofs.Beal.VariableOrbitRoomCubicProfile
import Mathlib.Tactic

/-! # The monic fourth-power division for the cubic mark -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicQuotient
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open Polynomial
open VariableOrbitRoomCubicProfile (e leading)

variable {K : Type*} [Field K]

def divisor (t : K) : K[X] := (X-C (t^2))^4

def quotient (g : ℕ) (t A B H : K) := X^g * e t A B H /ₘ divisor t

def rem (g : ℕ) (t A B H : K) := X^g * e t A B H %ₘ divisor t

theorem split (g : ℕ) (t A B H : K) :
    rem g t A B H + divisor t * quotient g t A B H = X^g * e t A B H :=
  modByMonic_add_div _ _

theorem monic (t : K) : (divisor t).Monic := (monic_X_sub_C _).pow _

theorem four (t : K) : (divisor t).natDegree = 4 := by
  rw [divisor,natDegree_pow,natDegree_X_sub_C,mul_one]

theorem short (g : ℕ) (t A B H : K) : (rem g t A B H).natDegree < 4 := by
  have ne : divisor t ≠ 1 := by
    intro h
    have := four t
    rw [h,natDegree_one] at this
    contradiction
  simpa only [rem,four] using natDegree_modByMonic_lt (X^g * e t A B H) (monic t) ne

theorem degree (g : ℕ) (t A B H : K) :
    (quotient g t A B H).natDegree ≤ g-1 := by
  rw [quotient,natDegree_divByMonic _ (monic t),four]
  have le : (X^g * e t A B H).natDegree ≤ g+3 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) (VariableOrbitRoomCubicProfile.degree ..))
  omega

theorem top {g : ℕ} (pos : 0<g) (t A B H : K) :
    (quotient g t A B H).coeff (g-1) = -2*H := by
  have id := congrArg (fun f : K[X] => f.coeff (3+g)) (split g t A B H)
  have first : (divisor t).coeff 4 = 1 := by
    simpa only [four] using (monic t).coeff_natDegree
  have small : (rem g t A B H).natDegree < 3+g := by have := short g t A B H; omega
  rwa [coeff_add,coeff_X_pow_mul,leading,coeff_eq_zero_of_natDegree_lt small,zero_add,
    show 3+g = 4+(g-1) by omega,
    coeff_mul_add_eq_of_natDegree_le (four t).le (degree g t A B H),first,one_mul] at id

#print axioms degree
#print axioms short
#print axioms top

end
end Proofs.Beal.VariableOrbitRoomCubicQuotient
