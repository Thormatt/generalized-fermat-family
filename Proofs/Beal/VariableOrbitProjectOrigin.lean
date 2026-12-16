module

public import Proofs.Beal.VariableOrbitProjectDiskExist
import Mathlib.Tactic

/-! # Lifting the nearby qth root and moving the origin -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectOrigin
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset MvPolynomial
variable {R K : Type*} [CommRing R] [Field K] {q d m : ℕ}

/-- Beyond the linear term the exponent of the small increment by
itself suffices, without a primality assumption on q. -/
theorem expansion (hq : 1 < q) (hd : 2 ≤ d) (t : R) :
    ∃ e : R, (1+(q:R)^d*t)^q = 1+(q:R)^(d+1)*(t+(q:R)*e) := by
  have divisible : (q:R)^(d+2) ∣
      ∑ j ∈ Ico 2 (q+1), ((q:R)^d*t)^j * (q.choose j:R) := by
    apply Finset.dvd_sum
    intro j hj
    have lo := (mem_Ico.mp hj).1
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _
  obtain ⟨e,he⟩ := divisible
  refine ⟨e,?_⟩
  rw [add_comm,add_pow,←sum_range_add_sum_Ico _ (by omega : 2 ≤ q+1)]
  simp only [one_pow,mul_one,he]
  rw [sum_range_succ,sum_range_one]
  simp only [pow_one,pow_zero,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one]
  rw [pow_succ (q:R) (d+1),pow_succ (q:R) d]
  ring

variable {π : R} [IsAdicComplete (Ideal.span {π}) R] {red : R →+* K}
    (surj : Function.Surjective red) (ker : ∀ x, red x = 0 ↔ π ∣ x)
    (hq : 1 < q) (redq : red (q:R) = 0)

include surj ker hq redq

/-- Any right side in 1+q^(d+1) R has a q-th root in 1+q^d R.
The principal ideal used for completeness only has to contain q. -/
theorem power (hd : 2 ≤ d) (w : R) :
    ∃ u : R, IsUnit u ∧ (q:R)^d ∣ u-1 ∧ u^q = 1+(q:R)^(d+1)*w := by
  obtain ⟨e,he⟩ := expansion (R:=MvPolynomial Unit R) hq hd (X ())
  let F := X () + (q:MvPolynomial Unit R)*e - C w
  have z : (q:MvPolynomial Unit K) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (C : K →+* MvPolynomial Unit K) redq
  have aff : map red F = C (-red w) + C 1 * X () := by
    simp [F,z,sub_eq_add_neg,add_comm]
  obtain ⟨t,ht⟩ := VariableOrbitProjectDiskExist.scalar surj ker F 1 _ one_ne_zero aff
  let f := eval (fun _ : Unit => t)
  have value : t + (q:R)*f e = w := by
    simpa only [F,map_sub,map_add,map_mul,map_natCast,eval_X,eval_C,sub_eq_zero] using ht
  refine ⟨1+(q:R)^d*t,?_,?_,?_⟩
  · apply Ideal.isUnit_of_sub_one_mem_jacobson
    refine IsAdicComplete.le_jacobson (Ideal.span {π}) (Ideal.mem_span_singleton.mpr ?_)
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_pow ((ker _).mp redq) (by omega)) _
  · rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rw [← value]
    simpa only [map_add,map_one,map_pow,map_mul,map_natCast,eval_X,f] using congrArg f he

theorem diagonal (hm : 2 ≤ m) {y : R} (deep : (q:R)^m ∣ y) :
    ∃ u : R, IsUnit u ∧ (q:R)^(2*m-1) ∣ u-1 ∧ u^q = 1-y^2 := by
  obtain ⟨w,rfl⟩ := deep
  obtain ⟨u,hu,du,eq⟩ := power surj ker hq redq (by omega : 2 ≤ 2*m-1) (-(w^2))
  refine ⟨u,hu,du,eq.trans ?_⟩
  rw [show 2*m-1+1=2*m by omega,mul_pow,←pow_mul,mul_comm m 2,mul_neg,sub_eq_add_neg]

/-- The original abscissa is x₀ u, where x₀ has constant q-th power
and the relative displacement retains the high input precision. -/
theorem move (hm : 2 ≤ m) {y x : R} (deep : (q:R)^m ∣ y)
    (point : 4*x^q = y^2-1) :
    ∃ x₀ u : R, x = x₀*u ∧ IsUnit u ∧ (q:R)^(2*m-1) ∣ u-1 ∧ 4*x₀^q = -1 := by
  obtain ⟨u,hu,du,eq⟩ := diagonal surj ker hq redq hm deep
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨x*z,u,?_,hu,du,?_⟩
  · rw [mul_assoc,mul_comm z,hz,mul_one]
  rw [mul_pow,← mul_assoc,point,←neg_sub,←eq,neg_mul,←mul_pow,hz,one_pow]

#print axioms expansion
#print axioms power
#print axioms diagonal
#print axioms move

end
end Proofs.Beal.VariableOrbitProjectOrigin
