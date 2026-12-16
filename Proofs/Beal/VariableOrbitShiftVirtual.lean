module

public import Proofs.Beal.VariableOrbitShiftPrimary
public import Proofs.Beal.VariableOrbitProjectZero
import Mathlib.Tactic

/-! # Real virtuality after extension

Map the real ideal root to the full field and then to the composite
field. Counting the resulting ideal power works even over the conductor.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftVirtual
open NumberField IsDedekindDomain FractionalIdeal VariableCover
open VariableRealFactor (O)
open VariableExclusion (powerClass)
open VariableQuotient (FI principal_count)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

variable {B E : Type*} [Field B] [Field E]

def image (f : B →+* E) {u : O B} (nu : u ≠ 0) : Eˣ :=
  Units.mk0 (f (algebraMap (O B) B u))
    ((map_ne_zero_iff f f.injective).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (O B) B)).mpr nu))

def cl (q : ℕ) (f : B →+* E) {u : O B} (nu : u ≠ 0) : PowerClasses q E :=
  powerClass q (image f nu)

variable (f : B →+* E) {u : O B} (nu : u ≠ 0) {q : ℕ}

@[simp] theorem image_val : (image f nu : E) = f (algebraMap (O B) B u) := rfl

theorem virtual [NumberField E] (hu : VariableOrbitRayAuxDirect.Virtual q u) :
    VariableOrbitProjectZero.Virtual q (cl q f nu) := by
  obtain ⟨I,hI⟩ := hu
  let _ : Algebra B E := f.toAlgebra
  let i := (algebraMap (𝓞 B) (𝓞 E)).comp (algebraMap (O B) (𝓞 B))
  have eq : ((I.map i : Ideal (𝓞 E)) : FI E)^q =
      spanSingleton (𝓞 E)⁰ (image f nu : E) := by
    rw [←coeIdeal_pow,←Ideal.map_pow,hI,Ideal.map_span,Set.image_singleton,
      coeIdeal_span_singleton]
    rfl
  refine ⟨image f nu,rfl,?_⟩
  intro P
  have e := congrArg (count E P) eq
  rw [count_pow,principal_count P (image f nu).ne_zero] at e
  exact dvd_neg.mp (e ▸ dvd_mul_right (q:ℤ) _)

#print axioms image_val
#print axioms virtual
end
end Proofs.Beal.VariableOrbitShiftVirtual
