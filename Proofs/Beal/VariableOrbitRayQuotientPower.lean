module

public import Proofs.Beal.VariableOrbitRayQuotientClass
import all Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Extracting a qth power from a ratio of conjugate quotients -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayQuotientPower
open NumberField FractionalIdeal
open VariableQuotient (FI j jO)
open VariableOrbitRayQuotientAction (X)
open VariableOrbitRayQuotientClass (Fixed Eigen)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {p q : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]

/-- In the anti-invariant part of Kˣ the unit ambiguity is a qth power. -/
theorem of_form (hpo : Odd p) (hqo : Odd q) (cop : q.Coprime p)
    {x : K} (hx : x≠0) (inv : j K x=x⁻¹)
    (form : ∃ (e : (𝓞 K)ˣ) (y : K), x=(e:K)*y^q) : ∃ y : K, x=y^q := by
  obtain ⟨e,y,eq⟩ := form
  obtain ⟨v,hv⟩ := VariableQuotient.unit_ratio hpo (hqo.coprime_two_right.mul_right cop) e
  have square : x^2=(v*(y/j K y))^q := by
    calc
      x^2 = x / j K x := by rw [inv,div_inv_eq_mul,sq]
      _ = _ := by rw [eq,map_mul,map_pow,mul_div_mul_comm,hv,mul_pow,div_pow]
  exact VariableQuotient.extract hqo.coprime_two_right hx square

/-- This form can also be used with a root ideal supplied by another equation. -/
theorem from_ideal (hpo : Odd p) (hqo : Odd q) (cop : q.Coprime p)
    {z : K} (hz : IsPrimitiveRoot z p) (σ : K ≃+* K) {d : ℕ} (classes : Eigen q σ d)
    {a b : ℤ} (nz : X a b z ≠ 0) {I : (FI K)ˣ}
    (root : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z)) (kill : (ClassGroup.mk K I)^q=1)
    (inv : ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹) :
    ∃ y : K, X a b (σ z) / (X a b z)^d = y^q := by
  have form := VariableOrbitRayQuotientClass.up_to_unit classes root kill inv
  rw [VariableOrbitRayQuotientAction.map_X] at form
  have ns : X a b (σ z) ≠ 0 := by
    rw [← VariableOrbitRayQuotientAction.map_X]
    exact (_root_.map_ne_zero σ).mpr nz
  exact of_form hpo hqo cop (div_ne_zero ns (pow_ne_zero _ nz))
    (VariableOrbitRayQuotientAction.conjugate hz σ a b d) form

/-- A single scalar on the minus q-torsion suffices for the twisted quotient. -/
theorem scalar_power (hpo : Odd p) (hqo : Odd q) (cop : q.Coprime p)
    {z : K} (hz : IsPrimitiveRoot z p) (σ : K ≃+* K) {d : ℕ} (classes : Eigen q σ d)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b (σ z) / (X a b z)^d = y^q := by
  obtain ⟨I,root,kill,inv⟩ := VariableQuotient.quotient_ideal hpo hqo.pos.ne' hz hg he hc
  exact from_ideal hpo hqo cop hz σ classes
    (VariableOrbitRayQuotientAction.nonzero hpo hz he hc) root kill inv

theorem quotient_power (hpo : Odd p) (hqo : Odd q) (cop : q.Coprime p)
    {z : K} (hz : IsPrimitiveRoot z p) (σ : K ≃+* K) (classes : Fixed q σ)
    {a b c : ℤ} (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b (σ z) / X a b z = y^q := by
  simpa only [pow_one] using scalar_power hpo hqo cop hz σ classes.eigen hg he hc

theorem power_at (hpo : Odd p) (hqo : Odd q) (cop : q.Coprime p)
    {z : K} (hz : IsPrimitiveRoot z p) (σ : K ≃+* K) {s : ℕ} (hs : σ z=z^s)
    (classes : Fixed q σ) {a b c : ℤ}
    (hg : Int.gcd (Int.gcd a b) c = 1) (he : a^p+b^p=c^q) (hc : c≠0) :
    ∃ y : K, X a b (z^s) / X a b z = y^q := by
  rw [←hs]
  exact quotient_power hpo hqo cop hz σ classes hg he hc

#print axioms of_form
#print axioms from_ideal
#print axioms scalar_power
#print axioms quotient_power
#print axioms power_at
end
end Proofs.Beal.VariableOrbitRayQuotientPower
