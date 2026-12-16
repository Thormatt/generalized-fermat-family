module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # The coefficient of the final column of the scaled modulus

Both identities hold in arbitrary commutative rings. In particular the
parameters may themselves be indeterminates over the local integers.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectModulus
open Finset Polynomial
noncomputable section

variable {R : Type*} [CommRing R] {q s : ℕ} [hq : Fact q.Prime]
    {π c : R} (deep : 2 ≤ s) (ram : (q:R) = π^(q-1)*c)

private theorem power_dvd (U : R) (i j : ℕ) (le : j ≤ s*i) :
    π^j ∣ (-(π^s*U))^i := by
  apply (pow_dvd_pow π le).trans
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_mul_right _ _)) _

include deep ram

theorem first (U V : R) :
    ∃ E : R, (V - π^s*U)^q = V^q +
      π^(s+(q-1))*(-c*U*V^(q-1) + π*E) := by
  have hq' := hq.out.two_le
  have middle : π^(s+(q-1)+1) ∣
      ∑ i ∈ Ico 2 q, (-(π^s*U))^i * V^(q-i) * (q.choose i:R) := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    have d : π^(q-1) ∣ (q.choose i:R) := by
      apply dvd_trans (b := (q:R))
      · exact ⟨c,ram⟩
      exact map_dvd (Nat.castRingHom R) (hq.out.dvd_choose_self (by omega) lt)
    rw [show s+(q-1)+1=s+1+(q-1) by omega,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (power_dvd U i _ (by nlinarith)) _) d
  have last : π^(s+(q-1)+1) ∣ (-(π^s*U))^q :=
    power_dvd U _ _ (by nlinarith [Nat.sub_add_cancel hq.out.one_le])
  obtain ⟨E,hE⟩ := dvd_add middle last
  refine ⟨E,?_⟩
  rw [sub_eq_add_neg,add_comm,add_pow,sum_range_succ,
    ←sum_range_add_sum_Ico _ hq',sum_range_succ,sum_range_one]
  simp only [pow_zero,pow_one,tsub_zero,tsub_self,one_mul,mul_one,Nat.choose_zero_right,
    Nat.choose_one_right,Nat.choose_self,Nat.cast_one]
  rw [add_assoc,hE,ram,pow_succ π (s+(q-1)),pow_add π s]
  ring

/-- Expansion after multiplying by the last linear factor. -/
theorem modulus (U W V : R) :
    ∃ E : R, (V - π^s*U)^q * (V + π^(s+(q-1))*W) =
      V^(q+1) + π^(s+(q-1))*((W-c*U)*V^q + π*E) := by
  obtain ⟨E,hE⟩ := first deep ram U V
  obtain ⟨b,hb⟩ : π ∣ π^(s+(q-1)) := dvd_pow_self _ (by omega)
  refine ⟨E*V + b*W*(-c*U*V^(q-1) + π*E),?_⟩
  have hp : V^q = V^(q-1)*V := (pow_sub_one_mul (NeZero.ne q) V).symm
  rw [hE,pow_succ V q,hb,hp]
  ring

/-- The modulus correction is defined coefficientwise, including after
base change to a polynomial ring in the input parameters. -/
theorem polynomial (U W : R) :
    ∃ M : R[X], (X - C (π^s*U))^q * (X + C (π^(s+(q-1))*W)) =
      X^(q+1) + C (π^(s+(q-1)))*M ∧ C π ∣ M - C (W-c*U)*X^q := by
  have hr : (q:R[X]) = (C π)^(q-1)*C c := by
    simpa only [map_natCast,map_mul,map_pow] using congrArg (C : R →+* R[X]) ram
  obtain ⟨E,hE⟩ := modulus deep hr (C U) (C W) X
  refine ⟨C (W-c*U)*X^q + C π*E,?_,?_⟩
  · simpa only [map_sub,map_mul,map_pow] using hE
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _

#print axioms first
#print axioms modulus
#print axioms polynomial
end
end Proofs.Beal.VariableOrbitProjectModulus
