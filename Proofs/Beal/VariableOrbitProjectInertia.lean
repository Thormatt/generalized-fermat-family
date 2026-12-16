module

public import Proofs.Beal.VariableOrbitProjectZero
import Mathlib.Tactic

/-! # The conductor orders of every signed virtual representative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectInertia
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitProjectZero (Virtual)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "θ" => VariableAwayFields.j E h

/-- The p-side involution acts by inertia at *each* place over p.
Choosing an exactly inverted representative makes all these orders
zero simultaneously. -/
theorem exact_orders {c : PowerClasses q E} (sign : powerMap q (θ).toRingHom c = c⁻¹) :
    ∃ y : Eˣ, powerClass q y = c ∧ (θ) (y:E) = (y:E)⁻¹ ∧
      ∀ P : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∈ P.asIdeal →
        WithZero.log (P.valuation E (y:E)) = 0 := by
  have inv : Function.Involutive θ := by
    intro a
    change (VariableAwayFields.sigma E h * VariableAwayFields.sigma E h) a = a
    rw [←sq,←VariableAwayFields.order_sigma E h,pow_orderOf_eq_one,AlgEquiv.one_apply]
  obtain ⟨y,hy,rep⟩ := VariableOrbitAdmissible.inverted θ inv sign
  have ξp := VariableAwayFields.xi_primitive E h
  exact ⟨y,rep,hy,VariableExceptional.exceptional_order θ ξp
    (VariableAwayFields.j_xi E h ξp.pow_eq_one) hy⟩

theorem orders {c : PowerClasses q E} (sign : powerMap q (θ).toRingHom c = c⁻¹)
    {x : Eˣ} (rep : powerClass q x = c) (P : HeightOneSpectrum (𝓞 E))
    (bad : (p:𝓞 E) ∈ P.asIdeal) : (q:ℤ) ∣ WithZero.log (P.valuation E (x:E)) := by
  obtain ⟨y,hy,_,ord⟩ := exact_orders E h sign
  exact VariableOrbitSevenVirtual.transfer (rep.trans hy.symm) P (by rw [ord P bad]; exact dvd_zero _)

/-- It therefore suffices to test one representative away from p. -/
theorem virtuality {c : PowerClasses q E} (sign : powerMap q (θ).toRingHom c = c⁻¹)
    {x : Eˣ} (rep : powerClass q x = c) (away : VariableOrbitSevenVirtual.Away p q x) :
    Virtual q c := by
  refine ⟨x,rep,fun P => ?_⟩
  by_cases bad : (p:𝓞 E) ∈ P.asIdeal
  · exact orders E h sign rep P bad
  exact away P bad

#print axioms exact_orders
#print axioms orders
#print axioms virtuality

end
end Proofs.Beal.VariableOrbitProjectInertia
