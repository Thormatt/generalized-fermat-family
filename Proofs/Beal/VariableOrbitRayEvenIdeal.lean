module

public import Proofs.Beal.VariableOrbitRayQuotientAction
public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # The fractional ideal attached to a virtual element -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayEvenIdeal
open NumberField IsDedekindDomain FractionalIdeal VariableClassAction
open VariableQuotient (FI principal_count ideal_root)
open VariableExclusion (Admissible powerClass)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000

variable {E : Type*} [Field E] [NumberField E] {q : ℕ} [hq : NeZero q]
    {J : E ≃+* E} {x : Eˣ} {I : (FI E)ˣ}

theorem root (good : Admissible q J x) :
    ∃ I : (FI E)ˣ, (I : FI E)^q = spanSingleton (𝓞 E)⁰ (x:E) := by
  have nx := spanSingleton_ne_zero_iff (S := (𝓞 E)⁰) |>.mpr x.ne_zero
  obtain ⟨A,hA,_⟩ := ideal_root hq.out nx (fun P => by
    rw [principal_count P x.ne_zero]
    exact dvd_neg.mpr (good.2 P))
  have ne : A ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.out] at hA
    exact nx hA.symm
  exact ⟨Units.mk0 A ne,hA⟩

theorem unique {A B : FI E} (na : A ≠ 0) (eq : A^q = B^q) : A = B := by
  obtain ⟨_,_,u⟩ := ideal_root hq.out (pow_ne_zero q na) (by
    intro P
    rw [count_pow]
    exact dvd_mul_right _ _)
  exact (u _ rfl).trans (u _ eq.symm).symm

variable (eq : (I : FI E)^q = spanSingleton (𝓞 E)⁰ (x:E))
include eq

omit hq in
theorem killed : (ClassGroup.mk E I)^q = 1 := by
  rw [← map_pow,ClassGroup.mk_eq_one_iff]
  exact (FractionalIdeal.isPrincipal_iff _).mpr ⟨(x:E),eq⟩

theorem inverted (good : Admissible q J x) :
    action E J (ClassGroup.mk E I) = (ClassGroup.mk E I)⁻¹ := by
  have h : ((ideal E J I : FI E) * (I : FI E))^q = 1^q := by
    rw [mul_pow,VariableOrbitRayQuotientAction.transport J eq,eq,good.1,← map_mul,
      inv_mul_cancel₀ x.ne_zero,map_one,one_pow]
  have inv : ideal E J I = I⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact Units.ext (unique (mul_ne_zero (ideal E J I).ne_zero I.ne_zero) h)
  rw [action_mk,inv,map_inv]

omit hq in
theorem principal (pr : ClassGroup.mk E I = 1) :
    ∃ (u : (𝓞 E)ˣ) (z : E), (x:E) = (u:E) * z^q := by
  rw [ClassGroup.mk_eq_one_iff,FractionalIdeal.isPrincipal_iff] at pr
  obtain ⟨z,hz⟩ := pr
  rw [hz, ← map_pow] at eq
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp eq
  exact ⟨u,z,hu.symm⟩

#print axioms root
#print axioms inverted
#print axioms principal

end
end Proofs.Beal.VariableOrbitRayEvenIdeal
