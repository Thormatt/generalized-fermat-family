module

public import Proofs.Beal.VariableOrbitRayQuotientAction
import Mathlib.Tactic

/-! # The scalar condition on the minus part of the class group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayQuotientClass
open NumberField FractionalIdeal
open VariableQuotient (FI j jO NoInvertedClasses)
open VariableClassAction (ideal action action_inverted action_mk)
open VariableOrbitRayQuotientAction (difference)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {q d : ℕ}

/-- Only this one automorphism has to act by a prescribed scalar on the
classes killed by q and inverted by complex conjugation. -/
def Eigen (q : ℕ) (σ : K ≃+* K) (d : ℕ) : Prop :=
  ∀ x : ClassGroup (𝓞 K), x^q=1 → action K (j K).toRingEquiv x=x⁻¹ → action K σ x=x^d

def Fixed (q : ℕ) (σ : K ≃+* K) : Prop :=
  ∀ x : ClassGroup (𝓞 K), x^q=1 → action K (j K).toRingEquiv x=x⁻¹ → action K σ x=x

variable {σ : K ≃+* K}

theorem Fixed.eigen (h : Fixed q σ) : Eigen q σ 1 := by
  intro x kill inv
  rw [pow_one]
  exact h x kill inv

/-- For odd q the older minus hypothesis kills every inverted class.
Replacing an ideal I by I/j(I) represents the square of its class, and
complex conjugation inverts this new ideal exactly. -/
theorem trivial (hqo : Odd q) (classes : NoInvertedClasses q K)
    (x : ClassGroup (𝓞 K)) (kill : x^q=1) (inv : action K (j K).toRingEquiv x=x⁻¹) :
    x=1 := by
  let J := (j K).toRingEquiv
  obtain ⟨I,rfl⟩ := VariableClassAction.onto K x
  have jj : J*J=1 := RingEquiv.ext (IsCMField.complexConj_apply_apply K)
  let A := I / ideal K J I
  have eq : ClassGroup.mk K A = (ClassGroup.mk K I)^2 := by
    rw [show A=I/ideal K J I from rfl,map_div,← action_mk,
      show action K J (ClassGroup.mk K I) = _ from inv,div_inv_eq_mul,sq]
  have act : ideal K J A = A⁻¹ := by
    unfold A
    rw [map_div,←VariableClassAction.ideal_mul,jj,VariableClassAction.ideal_one,inv_div]
  have flip : ringEquivOfRingEquiv K K (jO K) (A:FI K) = (A:FI K)⁻¹ := by
    change (ideal K J A:FI K) = _
    rw [act,Units.val_inv_eq_inv_val]
  have e := classes A (by rw [eq,pow_right_comm,kill,one_pow]) flip
  rw [eq] at e
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←hqo.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill) (orderOf_dvd_of_pow_eq_one e)

theorem of_minus (hqo : Odd q) (classes : NoInvertedClasses q K) (σ : K ≃+* K) :
    Fixed q σ := by
  intro x kill inv
  rw [trivial hqo classes x kill inv,map_one]

theorem principal (classes : Eigen q σ d) {I : (FI K)ˣ}
    (kill : (ClassGroup.mk K I)^q=1)
    (inv : ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹) :
    ClassGroup.mk K (ideal K σ I / I^d) = 1 := by
  rw [map_div,map_pow,←action_mk,div_eq_one]
  exact classes _ kill (action_inverted K (j K).toRingEquiv I inv)

/-- The twisted element is a qth power up to an integral unit. -/
theorem up_to_unit (classes : Eigen q σ d) {x : K} {I : (FI K)ˣ}
    (root : (I:FI K)^q = spanSingleton (𝓞 K)⁰ x) (kill : (ClassGroup.mk K I)^q=1)
    (inv : ringEquivOfRingEquiv K K (jO K) (I:FI K) = (I:FI K)⁻¹) :
    ∃ (e : (𝓞 K)ˣ) (y : K), σ x / x^d = (e:K)*y^q := by
  have eq := principal classes kill inv
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at eq
  obtain ⟨y,hy⟩ := eq
  have h := difference σ root d
  rw [hy,←map_pow] at h
  obtain ⟨e,he⟩ := spanSingleton_eq_spanSingleton.mp h
  exact ⟨e,y,he.symm⟩

#print axioms trivial
#print axioms of_minus
#print axioms principal
#print axioms up_to_unit
end
end Proofs.Beal.VariableOrbitRayQuotientClass
