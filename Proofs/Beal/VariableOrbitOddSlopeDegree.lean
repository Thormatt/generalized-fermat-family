module

public import Proofs.Beal.VariableOrbitRayAuxSparse
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # A low-degree Frobenius quotient with an invertible rational value -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddSlopeDegree
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
variable {R : Type*} [CommRing R] {q : ℕ}

def part (q : ℕ) (a b : R) : R[X] :=
  (C a+C b*X)^q * (C b+C a*X^q)

theorem degree [Nontrivial R] (q : ℕ) (a b : R) : (part q a b).natDegree ≤ 2*q := by
  have linear (x y : R) (n : ℕ) : (C x+C y*X^n).natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C];exact Nat.zero_le n
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  have one := linear a b 1
  rw [pow_one] at one
  unfold part
  refine (natDegree_mul_le).trans ?_
  rw [two_mul]
  apply Nat.add_le_add _ (linear b a q)
  apply natDegree_pow_le.trans
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left q one

theorem eval (q : ℕ) (a b w : R) :
    (part q a b).eval w = (a+b*w)^q * (b+a*w^q) := by
  simp only [part,eval_mul,eval_pow,eval_add,eval_C,eval_X]

theorem at_one (q : ℕ) (a b : R) (h : IsCoprime (q:R) (a+b)) :
    (part q a b).eval 1 = (part q b a).eval 1 ∧ IsCoprime ((q:R)^2) ((part q a b).eval 1) := by
  simp only [eval,one_pow,mul_one,add_comm b a]
  exact ⟨trivial,h.pow.mul_right h.pow_left⟩

theorem at_neg (odd : Odd q) (a b : R) (h : IsCoprime (q:R) (a-b)) :
    (part q a b).eval (-1) = (part q b a).eval (-1) ∧
      IsCoprime ((q:R)^2) ((part q a b).eval (-1)) := by
  simp only [eval,odd.neg_one_pow,mul_one,←sub_eq_add_neg,show b-a = -(a-b) from
    (neg_sub a b).symm,odd.neg_pow,mul_neg,neg_mul]
  exact ⟨trivial,(h.pow.mul_right h.pow_left).neg_right⟩

/-- One of the two rational inputs cancels the proportionality constant. -/
theorem anchor [hq : Fact q.Prime] (odd : Odd q) {a b : ℤ} (cop : IsCoprime a b) :
    ∃ x : R, (part q (a:R) b).eval x = (part q (b:R) a).eval x ∧
      IsCoprime ((q:R)^2) ((part q (a:R) b).eval x) := by
  have prime := Nat.prime_iff_prime_int.mp hq.out
  by_cases h : (q:ℤ) ∣ a+b
  · have ne : ¬(q:ℤ) ∣ a-b := by
      intro e
      have nt : ¬(q:ℤ) ∣ 2 := by
        norm_cast
        exact Nat.not_dvd_of_pos_of_lt (by decide) (hq.out.two_le.lt_of_ne (by rintro rfl; exact (by decide : ¬ Odd 2) odd))
      have da := prime.dvd_or_dvd (show (q:ℤ)∣2*a by
        rw [show 2*a = (a+b)+(a-b) by ring];exact dvd_add h e)
      exact prime.not_isUnit (cop.isUnit_of_dvd' (da.resolve_left nt)
        (by simpa using dvd_sub h (da.resolve_left nt)))
    refine ⟨-1,at_neg odd _ _ ?_⟩
    simpa using (prime.coprime_iff_not_dvd.mpr ne).intCast (R:=R)
  refine ⟨1,at_one q _ _ ?_⟩
  simpa using (prime.coprime_iff_not_dvd.mpr h).intCast (R:=R)

#print axioms degree
#print axioms anchor

end
end Proofs.Beal.VariableOrbitOddSlopeDegree
