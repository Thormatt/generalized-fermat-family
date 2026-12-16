module

public import Proofs.Beal.VariableOrbitClassMinus
import Mathlib.Tactic

/-! # Characters on the minus part of the base class group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneDual
open NumberField VariableClassAction
open VariableQuotient (j)
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℕ} {G : Type*} [CommGroup G]

/-- If there is no q-torsion inverted by J, raising to q permutes
the finite set inverted by J. This also kills the dual minus space. -/
theorem kill {C : Type*} [CommGroup C] [Finite C] (odd : Odd q)
    (J : C ≃* C) (invol : Function.Involutive J)
    (test : ∀ x : C, x^q = 1 → J x = x⁻¹ → x = 1)
    (ψ : C →* G) (exponent : ∀ x, ψ x ^ q = 1) (sign : ∀ x, ψ (J x) = (ψ x)⁻¹)
    (x : C) : ψ x = 1 := by
  let A := {y : C // J y = y⁻¹}
  let f : A → A := fun y => ⟨y.1^q, by rw [map_pow,y.property,inv_pow]⟩
  have inj : Function.Injective f := by
    intro y z e
    apply Subtype.ext
    apply div_eq_one.mp
    apply test
    · rw [div_pow, div_eq_one]
      exact congrArg Subtype.val e
    rw [map_div,y.property,z.property,inv_div,div_inv_eq_mul,div_eq_mul_inv,mul_comm]
  let a : A := ⟨x / J x,by rw [map_div,invol x,inv_div]⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj a
  have eq : y.1^q = x / J x := congrArg Subtype.val hy
  have sqr := congrArg ψ eq
  rw [map_pow,exponent,map_div,sign,div_inv_eq_mul,←sq] at sqr
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←odd.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (exponent _))
    (orderOf_dvd_of_pow_eq_one sqr.symm)

variable {p : ℕ} [Fact p.Prime] {B : Type*} [Field B] [NumberField B]
    [IsCMField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    (hv : IsPrimitiveRoot v p)
include hv in
theorem of_inverse (large : 2 < p) (odd : Odd q) {L : ℕ → ℕ}
    (test : VariableOrbitJacobiLinear.Certificate q (-1 : (ZMod p)ˣ) L)
    (ψ : ClassGroup (𝓞 B) →* G) (exponent : ∀ x, ψ x ^ q = 1)
    (sign : ∀ x, ψ (action B (j B).toRingEquiv x) = (ψ x)⁻¹)
    (C : ClassGroup (𝓞 B)) : ψ C = 1 := by
  apply kill odd (action B (j B).toRingEquiv) _ _ ψ exponent sign C
  · intro x
    have eq : (j B).toRingEquiv * (j B).toRingEquiv = 1 :=
      RingEquiv.ext (IsCMField.complexConj_apply_apply B)
    change (action B (j B).toRingEquiv * action B (j B).toRingEquiv) x = x
    rw [←map_mul,eq,map_one]
    rfl
  · exact fun _ kill inv => VariableOrbitClassMinus.minus hv large odd test kill inv

#print axioms of_inverse

end
end Proofs.Beal.VariableOrbitRayOneDual
