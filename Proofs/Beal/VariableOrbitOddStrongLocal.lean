module

public import Proofs.Beal.VariableOrbitJacobiResidue
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Orders at primitive divisors of a sum of odd powers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddStrongLocal
open IsDedekindDomain
noncomputable section
set_option maxHeartbeats 1000000

/-- Only split primes away from the linear factor are constrained. -/
def Good (p q : ℕ) (a b : ℤ) : Prop :=
  ∀ r : ℕ, r.Prime → r%p=1 → (r:ℤ)∣a^p+b^p → ¬(r:ℤ)∣a+b →
    ∃ (k : ℕ) (t : ℤ), a^p+b^p=(r:ℤ)^(q*k)*t ∧ ¬(r:ℤ)∣t

variable {p q : ℕ} {a b : ℤ}

theorem Good.swap (h : Good p q a b) : Good p q b a := by
  simpa only [Good,add_comm (b^p) (a^p),add_comm b a] using h

theorem order {R : Type*} [CommRing R] [IsDedekindDomain R]
    (hpo : Odd p) (P : HeightOneSpectrum R) (hp : (p:R) ∉ P.asIdeal)
    {x y z r t : R} {k : ℕ} (hz : z^p=1) (hab : IsCoprime x y)
    (he : x^p+y^p=r^(q*k)*t) (unit : t∉P.asIdeal) :
    (q:ℤ) ∣ WithZero.log (P.intValuation (x+y*z)) := by
  by_cases h : x+y*z ∈ P.asIdeal
  · let : P.asIdeal.IsPrime := P.isPrime
    have hb : y ∉ P.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (hab.add_mul_left_left z) h
    have hv : P.intValuation z = 1 :=
      (pow_eq_one_iff_of_nonneg zero_le hpo.pos.ne').mp (by rw [←map_pow,hz,map_one])
    obtain ⟨u,hu⟩ := VariableQuotient.factor hpo hz x y
    have hunit : P.intValuation (p*(-(y*z))^(p-1)) = 1 := by
      rw [map_mul,HeightOneSpectrum.intValuation_eq_one_iff.mpr hp,map_pow,
        Valuation.map_neg,map_mul,HeightOneSpectrum.intValuation_eq_one_iff.mpr hb,hv]
      simp
    have small := (P.intValuation_lt_one_iff_mem ((x+y*z)*u)).mpr
      (P.asIdeal.mul_mem_right _ h)
    have hval := congrArg P.intValuation (hu.symm.trans he)
    rw [map_mul,P.intValuation.map_add_eq_of_lt_left (small.trans_eq hunit.symm),
      hunit,mul_one,map_mul,HeightOneSpectrum.intValuation_eq_one_iff.mpr unit,
      mul_one,map_pow] at hval
    rw [hval,WithZero.log_pow,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    exact dvd_mul_right _ _
  · simp [HeightOneSpectrum.intValuation_eq_one_iff.mpr h]

#print axioms Good.swap
#print axioms order

end
end Proofs.Beal.VariableOrbitOddStrongLocal
