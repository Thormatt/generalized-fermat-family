module

public import Proofs.Beal.VariableOrbitRayOneExtend
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

/-! # Inverted q-torsion modulo extension from a fixed subfield

The subgroup of extended classes is fixed pointwise. Its intersection
with the inverted q-torsion is trivial for odd q.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankMinus
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableClassAction

variable {q : ℕ} {B : Type*} [Field B] [NumberField B]

def negative (q : ℕ) (σ : B ≃+* B) : Subgroup (ClassGroup (𝓞 B)) where
  carrier := {x | x^q=1 ∧ action B σ x=x⁻¹}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨by rw [mul_pow,hx.1,hy.1,one_mul],?_⟩
    rw [map_mul,hx.2,hy.2,mul_inv]
  inv_mem' {x} hx := by
    refine ⟨by rw [inv_pow,hx.1,inv_one],?_⟩
    rw [map_inv,hx.2]

variable (σ : B ≃+* B)

theorem prime_power [Fact q.Prime] :
    ∃ n : ℕ, Nat.card {x : ClassGroup (𝓞 B) // x^q=1 ∧ action B σ x=x⁻¹} = q^n := by
  have hd : IsPGroup q (negative q σ) := by
    intro x
    exact ⟨1,by rw [pow_one]; exact Subtype.ext x.prop.1⟩
  exact hd.exists_card_eq

variable (C : Type*) [Field C] [NumberField C] [Algebra C B]
    (fix : ∀ x, σ (algebraMap C B x) = algebraMap C B x)
local notation "f" => ClassGroup.extendedHom (𝓞 C) (𝓞 B)

include fix in
theorem fixed (x : ClassGroup (𝓞 C)) : action B σ (f x) = f x := by
  rw [← VariableOrbitRayOneExtend.commute (1 : C ≃+* C) σ fix,map_one]
  rfl

include fix in
theorem inject (odd : Odd q) :
    Function.Injective ((QuotientGroup.mk' (f).range).comp (negative q σ).subtype) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  have eq : (x.val : ClassGroup (𝓞 B) ⧸ (f).range) = 1 := hx
  obtain ⟨y,e⟩ := (QuotientGroup.eq_one_iff x.val).mp eq
  have same := fixed σ C fix y
  rw [e,x.prop.2] at same
  have sq : x.val^2 = 1 := by rw [pow_two,← inv_eq_iff_mul_eq_one]; exact same
  have one : x.val = 1 := by
    rw [← orderOf_eq_one_iff,← Nat.dvd_one,← odd.coprime_two_right]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one x.prop.1)
      (orderOf_dvd_of_pow_eq_one sq)
  exact Subtype.ext one

include fix in
theorem dvd (odd : Odd q) :
    Nat.card {x : ClassGroup (𝓞 B) // x^q=1 ∧ action B σ x=x⁻¹} ∣ (f).range.index := by
  rw [Subgroup.index_eq_card]
  change Nat.card (negative q σ) ∣ _
  exact Subgroup.card_dvd_of_injective _ (inject σ C fix odd)

#print axioms prime_power
#print axioms fixed
#print axioms inject
#print axioms dvd

end
end Proofs.Beal.VariableOrbitRankMinus
