module

public import Proofs.Beal.VariableClassAction
public import Proofs.Beal.VariableOrbitClassCount
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Proofs.Beal.ExceptionalUnramifiedCharacter
import Mathlib.Tactic

/-! # Extension of ideals and conjugation on class groups -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneExtend

open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitClassCount (prime)
noncomputable section
set_option maxHeartbeats 1200000

variable {E : Type*} [Field E] [NumberField E]

theorem prime_eq (σ : E ≃+* E) (P Q : HeightOneSpectrum (𝓞 E))
    (h : P.asIdeal.map (RingOfIntegers.mapRingEquiv σ).toRingHom = Q.asIdeal) :
    action E σ (ClassGroup.mk0 (prime P)) = ClassGroup.mk0 (prime Q) := by
  rw [ExceptionalUnramifiedCharacter.action_eq, ClassGroup.mulEquiv_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext h)

variable {B : Type*} [Field B] [NumberField B] [Algebra B E]

theorem commute (s : B ≃+* B) (σ : E ≃+* E)
    (compat : ∀ x, σ (algebraMap B E x) = algebraMap B E (s x))
    (C : ClassGroup (𝓞 B)) :
    ClassGroup.extendedHom (𝓞 B) (𝓞 E) (action B s C) =
      action E σ (ClassGroup.extendedHom (𝓞 B) (𝓞 E) C) := by
  have eq : (algebraMap (𝓞 B) (𝓞 E)).comp (RingOfIntegers.mapRingEquiv s).toRingHom =
      (RingOfIntegers.mapRingEquiv σ).toRingHom.comp (algebraMap (𝓞 B) (𝓞 E)) :=
    RingHom.ext fun x => RingOfIntegers.ext (compat (x:B)).symm
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective C
  rw [ExceptionalUnramifiedCharacter.action_eq, ExceptionalUnramifiedCharacter.action_eq,
    ClassGroup.mulEquiv_mk0, ClassGroup.extendedHom_mk0,
    ClassGroup.extendedHom_mk0, ClassGroup.mulEquiv_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change (I.val.map (RingOfIntegers.mapRingEquiv s).toRingHom).map (algebraMap (𝓞 B) (𝓞 E)) =
    (I.val.map (algebraMap (𝓞 B) (𝓞 E))).map (RingOfIntegers.mapRingEquiv σ).toRingHom
  rw [Ideal.map_map,Ideal.map_map,eq]

#print axioms prime_eq
#print axioms commute

end
end Proofs.Beal.VariableOrbitRayOneExtend
