module

public import Proofs.Beal.VariableOrbitJacobiExtract
public import Proofs.Beal.VariableRealFactor
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # A normalized cyclotomic factor for both infinity branches

The real factor contains the extra (1−z)(1−z⁻¹). Multiplying by the
signed factor and changing the sign gives the square of the normalized
linear factor. The same exponent k applies at every conjugate.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityPower
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableRealFactor
open VariableOrbitRayQuotientAction (X)
open VariableQuotient (linear_ne)

def Data (p q : ℕ) (a b : ℤ) {B : Type*} [Field B] (z : B) : Prop :=
  (a:B)+b*z ≠ 0 ∧ ∃ (k : ℕ) (v : B), (p:B)^k*((a:B)+b*z)/(1-z) = v^q

private theorem square {B : Type*} [Field B] {a b z u w : B}
    (nz : z ≠ 0) (ne : z ≠ 1) (nb : b+a*z ≠ 0)
    (eq : u^2*((a+b)^2-(2-(z+z⁻¹))*(a*b)) = (2-(z+z⁻¹))*w) :
    (u*(a+b*z)/(1-z))^2 = -((a+b*z)/(b+a*z) * w) := by
  have h := sub_ne_zero.mpr ne.symm
  have scale : u^2*((a+b*z)*(b+a*z)) = -(1-z)^2*w := by
    have e := congrArg (z * ·) eq
    rw [mul_left_comm,← mul_assoc z,
      show z*((a+b)^2-(2-(z+z⁻¹))*(a*b)) = (a+b*z)*(b+a*z) by field_simp; ring,
      show z*(2-(z+z⁻¹)) = -(1-z)^2 by field_simp; ring] at e
    exact e
  rw [div_pow,mul_pow,div_mul_eq_mul_div,← neg_div,
    div_eq_div_iff (pow_ne_zero 2 h) nb]
  linear_combination (a+b*z)*scale

variable {p q : ℕ} [hp : Fact p.Prime] {a b c : ℤ}
    {B : Type*} [Field B] [NumberField B] [IsCMField B] {z : B} (hz : IsPrimitiveRoot z p)

theorem power (op : Odd p) (oq : Odd q) (he : a^p+b^p=c^q) (hc : c≠0)
    (signed : ∃ v : B, X a b z = v^q)
    {k : ℕ} {y : O B} (eq : (p:O B)^(2*k)*quadratic hz a b = delta hz*y^q) :
    ∃ v : B, (p:B)^k*((a:B)+b*z)/(1-z) = v^q := by
  have za := linear_ne op hz he hc
  have zb := linear_ne op hz ((add_comm _ _).trans he) hc
  have nz := hz.ne_zero hp.out.ne_zero
  have ne := hz.ne_one hp.out.one_lt
  obtain ⟨v,hv⟩ := signed
  let f := algebraMap (O B) B
  have scale := congrArg f eq
  dsimp only [f] at scale
  rw [map_mul,map_pow,map_natCast,map_mul,map_pow,map_delta,
    quadratic,map_sub,map_pow,map_add,map_mul,map_delta,map_mul,
    map_intCast,map_intCast,mul_comm 2 k,pow_mul] at scale
  apply VariableQuotient.extract oq.coprime_two_right (y:=-(v*f y))
    (div_ne_zero (mul_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) za)
      (sub_ne_zero.mpr ne.symm))
  rw [oq.neg_pow,mul_pow v,← hv]
  exact square nz ne zb scale

theorem of_certificate [Fact q.Prime] [IsCyclotomicExtension {p} ℚ B]
    (large : 2<p) (odd : Odd q) (cop : q.Coprime p)
    {L : ℕ → ℕ} (base : VariableOrbitJacobiLinear.Certificate q (-1:(ZMod p)ˣ) L)
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0)
    {k : ℕ} {y : O B} (eq : (p:O B)^(2*k)*quadratic hz a b = delta hz*y^q) :
    Data p q a b z := by
  have op := hp.out.odd_of_ne_two large.ne'
  refine ⟨linear_ne op hz he hc,k,?_⟩
  exact power hz op odd he hc (VariableOrbitJacobiExtract.power hz large odd cop base hg he hc) eq

#print axioms power
#print axioms of_certificate

end
end Proofs.Beal.VariableOrbitRankInfinityPower
