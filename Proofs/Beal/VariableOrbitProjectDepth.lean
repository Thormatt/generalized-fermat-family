module

public import Proofs.Beal.VariableOrbitDiagonalRestricted
import Mathlib.Tactic

/-! # Exact depth on the diagonal for an arbitrary conductor exponent -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectDepth
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q e : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {a b u : ℤ}

omit hp in
theorem sum_unit (big : 2<q) (cop : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a-b) :
    ¬ (q:ℤ) ∣ a+b := by
  intro ds
  have prime := Nat.prime_iff_prime_int.mp hq.out
  have dm := (dvd_pow_self (q:ℤ) (by decide : 2≠0)).trans depth
  have da : (q:ℤ) ∣ 2*a := by rw [show (2:ℤ)*a = (a+b)+(a-b) by ring];exact dvd_add ds dm
  have no : ¬ (q:ℤ) ∣ 2 := by
    intro h
    have le := Int.le_of_dvd (show (0:ℤ)<2 by decide) h
    omega
  have d := (prime.dvd_or_dvd da).resolve_left no
  exact prime.not_isUnit (cop.isUnit_of_dvd' d ((dvd_add_right d).mp ds))

theorem diff (large : 2<p) (cop : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) : a-b≠0 := by
  intro eq
  obtain rfl := sub_eq_zero.mp eq
  have unit : IsUnit a := cop.isUnit_of_dvd' (dvd_refl _) (dvd_refl _)
  rw [←two_mul] at sum
  have prime : Prime (2:ℤ) := by norm_num
  have no : ¬ (2:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast ((hp.out.odd_of_ne_two large.ne').not_two_dvd_nat)
  have du : (2:ℤ) ∣ u :=
    prime.dvd_of_dvd_pow ((prime.dvd_or_dvd (show (2:ℤ) ∣ (p:ℤ)^e*u^q from
      sum ▸ dvd_mul_right 2 a)).resolve_left fun h => no (prime.dvd_of_dvd_pow h))
  have dd : (2:ℤ)^2 ∣ 2*a := by
    rw [sum]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd du 2).trans
      (pow_dvd_pow _ hq.out.two_le)) _
  rw [sq,mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at dd
  exact prime.not_isUnit (isUnit_of_dvd_unit dd unit)

theorem extract (large : 2<p) (big : 2<q) (cop : IsCoprime a b)
    (sum : a+b=(p:ℤ)^e*u^q) (depth : (q:ℤ)^2 ∣ a-b) :
    (¬ (q:ℤ) ∣ a+b) ∧ ∃ (m : ℕ) (D : ℤ), 2≤m ∧ a-b=(q:ℤ)^m*D ∧ ¬ (q:ℤ) ∣ D := by
  refine ⟨sum_unit big cop depth,?_⟩
  obtain ⟨w,hw⟩ := depth
  have nw : w≠0 := fun h => diff large cop sum (by rw [hw,h,mul_zero])
  have pr := Nat.prime_iff_prime_int.mp hq.out
  obtain ⟨D,hd,nd⟩ := (pr.finiteMultiplicity_iff_ne_zero.mpr nw).exists_eq_pow_mul_and_not_dvd
  exact ⟨2+multiplicity (q:ℤ) w,D,by omega,by rw [pow_add,mul_assoc,←hd,hw],nd⟩

#print axioms diff
#print axioms extract

end
end Proofs.Beal.VariableOrbitProjectDepth
