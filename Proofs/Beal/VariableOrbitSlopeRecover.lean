module

public import Proofs.Beal.VariableOrbitSlopeBoundary
import all Proofs.Beal.VariableCrossBuckets
import Mathlib.Tactic

/-! # Recovering polynomial divisibility from all the folded coefficients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeRecover
open Polynomial Finset VariableSlope VariableCrossBuckets
open VariableOrbitSlopeTrace (column active)
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeChebyshev (trace)
noncomputable section
set_option maxHeartbeats 1350000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

section Polynomial
variable {S : Type*} [CommRing S]

theorem monomial_difference (p n : ℕ) :
    (X:S[X])^p-1 ∣ X^n-X^(n%p) := by
  have e : (X:S[X])^n = X^(n%p)*(X^p)^(n/p) := by
    rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [e,←mul_sub_one]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one _ _) _

private theorem congruent (f : S[X]) :
    X^p-1 ∣ f-∑ i ∈ range p, C (fold p i f)*X^i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add,add_mul,sum_add_distrib,add_sub_add_comm]
    exact dvd_add hf hg
  | monomial n b =>
    rw [←C_mul_X_pow_eq_monomial,sum_eq_single_of_mem (n%p)
      (mem_range.mpr (Nat.mod_lt n hp.out.pos))]
    · rw [fold_term,ite_eq_left rfl,←mul_sub]
      exact dvd_mul_of_dvd_right (monomial_difference p n) _
    intro i _ ne
    rw [fold_term,ite_eq_right ne.symm,map_zero,zero_mul]

end Polynomial

local notation "R" => ZMod (q^2)
local notation "Q" => ZMod q

omit hq in
theorem divisible (t : R) (z : ∀ i<p, bucket p q t i=0) :
    cyclotomic p R ∣ crossDifference q 1 t := by
  have h := congruent (p:=p) (crossDifference q 1 t)
  rw [sum_eq_zero (fun i hi => by rw [fold_cross,z i (mem_range.mp hi),map_zero,zero_mul]),
    sub_zero] at h
  exact (cyclotomic.dvd_X_pow_sub_one p R).trans h

theorem lift (ne : q≠p) (po : Odd p) (odd : Odd q) {u : Q} (nu : u≠0)
    (z : ∀ i ∈ active p q, (column p q i).eval (trace u)=0) :
    ∃ t : R, π q t=u ∧ cyclotomic p R ∣ crossDifference q 1 t := by
  obtain ⟨t,eq,zero⟩ := VariableOrbitSlopeInterior.lift ne po u
  refine ⟨t,eq,divisible t (VariableOrbitSlopeBoundary.all odd t zero ?_)⟩
  intro i hi
  exact VariableOrbitSlopeInterior.recover odd t (eq.trans_ne nu) hi
    (by rw [eq];exact z i hi)

#print axioms monomial_difference
#print axioms divisible
#print axioms lift

end
end Proofs.Beal.VariableOrbitSlopeRecover
