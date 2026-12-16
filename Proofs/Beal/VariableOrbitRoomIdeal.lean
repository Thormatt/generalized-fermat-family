module

public import Proofs.Beal.VariableOrbitProjectZero
public import Proofs.Beal.VariableQuotient
import Mathlib.Tactic

/-! # Virtuality from a principal ideal power -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomIdeal
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField FractionalIdeal
open VariableExclusion (powerClass)
open VariableQuotient (FI principal_count)
open VariableOrbitProjectZero (Virtual)
open scoped nonZeroDivisors

variable {E : Type} [Field E]

def unit (x : 𝓞 E) (nx : x ≠ 0) : Eˣ :=
  Units.mk0 (algebraMap (𝓞 E) E x)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)).mpr nx)

theorem unit_val (x : 𝓞 E) (nx : x ≠ 0) : (unit x nx : E) = (x:E) := rfl

/-- Count the fractional ideal at each finite prime, including those above q. -/
theorem virtual [NumberField E] {q : ℕ} [Fact q.Prime] {x : 𝓞 E} (nx : x ≠ 0)
    {I : Ideal (𝓞 E)} (eq : Ideal.span {x} = I^q) :
    Virtual q (powerClass q (unit x nx)) := by
  have root : (I : FI E)^q = spanSingleton (𝓞 E)⁰ (unit x nx : E) := by
    rw [← coeIdeal_pow,← eq,coeIdeal_span_singleton]
    rfl
  refine ⟨unit x nx,rfl,fun P => ?_⟩
  have e := congrArg (count E P) root
  rw [count_pow,principal_count P (unit x nx).ne_zero] at e
  exact dvd_neg.mp (e ▸ dvd_mul_right (q:ℤ) _)

#print axioms unit_val
#print axioms virtual

end
end Proofs.Beal.VariableOrbitRoomIdeal
