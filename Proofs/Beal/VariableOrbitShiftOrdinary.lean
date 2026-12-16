module

public import Proofs.Beal.VariableOrbitProjectAxisLinear
import Mathlib.Tactic

/-! # The ordinary axis supplies the same shifted linear data

The original signed equation supplies the conjugate quotient directly.
The real power on this branch needs no conductor factor. Interchanging
the two bases if necessary puts the q-squared divisibility on the second
base.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftOrdinary
open NumberField VariableRealFactor
open VariableOrbitProjectAxisLinear (Data linear)
open VariableOrbitJacobiLinear (Certificate)
noncomputable section
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (hv : IsPrimitiveRoot v p) (h : VariableAwayFields.Range p q)
    (odd : Odd q) {L : ℕ → ℕ} (weights : Certificate q (-1:(ZMod p)ˣ) L)
    {a b c : ℤ} {y : O B}

include h odd weights in
theorem ordinary (ab : a*b ≠ 0) (prim : Int.gcd (Int.gcd a b) c=1)
    (eq : a^p+b^p=c^q) (hc : c≠0) (power : quadratic hv a b = y^q) :
    Data p q 0 a b v := by
  have op := hp.out.odd_of_ne_two h.odd.ne'
  have cp := (Nat.coprime_primes hq.out hp.out).mpr h.ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  have signed := VariableOrbitJacobiExtract.power hv h.odd odd cp weights prim eq hc
  exact ⟨ha,hb,VariableQuotient.linear_ne op hv eq hc,
    linear hv op odd cp eq hc signed (k:=0) (Y:=y) (by simpa using power)⟩

include h odd weights in
theorem exclude (ab : a*b ≠ 0) (prim : Int.gcd (Int.gcd a b) c=1)
    (eq : a^p+b^p=c^q) (hc : c≠0) (cop : IsCoprime a b)
    (depth : (q:ℤ)^2 ∣ a*b) (power : quadratic hv a b = y^q)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b →
      Data p q k a b v → False) : False := by
  have pr := Nat.prime_iff_prime_int.mp hq.out
  by_cases ha : (q:ℤ) ∣ a
  · have hb : ¬ (q:ℤ) ∣ b := fun d => pr.not_isUnit (cop.isUnit_of_dvd' ha d)
    have d := (pr.coprime_iff_not_dvd.mpr hb).pow_left.dvd_of_dvd_mul_right depth
    have symm : quadratic hv b a=quadratic hv a b := by unfold quadratic; ring
    rw [Int.gcd_comm a b] at prim
    rw [mul_comm a b] at ab
    exact axis cop.symm d (ordinary hv h odd weights ab prim ((add_comm _ _).trans eq)
      hc (symm.trans power))
  have d := (pr.coprime_iff_not_dvd.mpr ha).pow_left.dvd_of_dvd_mul_left depth
  exact axis cop d (ordinary hv h odd weights ab prim eq hc power)

#print axioms ordinary
#print axioms exclude
end
end Proofs.Beal.VariableOrbitShiftOrdinary
