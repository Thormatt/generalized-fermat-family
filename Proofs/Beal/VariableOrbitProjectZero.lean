module

public import Proofs.Beal.VariableOrbitRayTop
import Mathlib.Tactic

/-! # Descent of a signed virtual class fixed by the tame action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectZero
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "Cl" => ClassGroup (𝓞 E)

/-- Unconditional divisibility of the orders of a representative at
every finite prime, including primes above q. -/
def Virtual {F : Type*} [Field F] [NumberField F] (q : ℕ) (c : PowerClasses q F) : Prop :=
  ∃ y : Fˣ, powerClass q y = c ∧ ∀ P : HeightOneSpectrum (𝓞 F),
    (q:ℤ) ∣ WithZero.log (P.valuation F (y:F))

/-- Full virtuality meets the weaker order conditions for *any* choice
of branch parameter. This permits reuse of the branch-independent
tame norm argument with no hypothesis on the origin of the class. -/
theorem admissible {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {c : PowerClasses n F} {J : F →+* F}
    (virt : Virtual n c) (sign : powerMap n J c = c⁻¹) (β : F) :
    VariableSplitTameCriterion.Admissible n β J c := by
  obtain ⟨y,hy,dv⟩ := virt
  exact ⟨⟨y,hy.symm,fun P _ => dv P⟩,sign⟩

include hv in
theorem fixed (base : VariableQuotient.NoInvertedClasses q B) {c : PowerClasses q E}
    (virt : Virtual q c) (sign : powerMap q (θ).toRingHom c = c⁻¹)
    (fix : powerMap q (σ₀).toRingHom c = c) : c = 1 :=
  VariableOrbitRayTop.fixed E h hv .unramified gen base (admissible virt sign _) fix

#print axioms admissible
#print axioms fixed

end
end Proofs.Beal.VariableOrbitProjectZero
