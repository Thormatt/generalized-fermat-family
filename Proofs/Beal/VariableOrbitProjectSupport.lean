module

public import Proofs.Beal.VariableOrbitProjectInertia
public import Proofs.Beal.VariableOrbitProjectKernel
public import Proofs.Beal.VariableSplitGoodPrime
public import Proofs.Beal.VariableSplitCoverAction
import Mathlib.Tactic

/-! # Virtuality for negative classes at a conductor-supported scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSupport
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
open VariableSplitSigned (signedCharacter)
open VariableOrbitProjectKernel (norm)
variable {d β : E} [IsDedekindDomain (Cover q d)] (hβ : β^2 = d) (ne : β ≠ 0)
local notation "χ" => signedCharacter q hβ ne
local notation "J" => ClassGroup (Cover q d)

/-- For a split parameter it suffices that 2β have qth-power valuations
away from p. At the omitted places only the sign is needed. -/
theorem virtuality
    (support : ∀ P : HeightOneSpectrum (𝓞 E), (p:𝓞 E) ∉ P.asIdeal →
      ∃ γ, P.valuation E (2*β) = γ^q)
    (x : J) (sign : powerMap q (θ).toRingHom (χ x) = (χ x)⁻¹) :
    Virtual q (χ x) := by
  obtain ⟨y,rep,good⟩ := VariableSplitGoodPrime.representative hβ ne x
  exact VariableOrbitProjectInertia.virtuality E h sign rep.symm
    (fun P away => good P (support P away))

theorem zpow {n : ℤ} (scale : 2*β = (p:E)^n)
    (x : J) (sign : powerMap q (θ).toRingHom (χ x) = (χ x)⁻¹) :
    Virtual q (χ x) := by
  refine virtuality E h hβ ne ?_ x sign
  intro P away
  have unit : P.valuation E (p:E) = 1 := by
    simpa only [map_natCast] using (P.valuation_eq_one_iff_notMem (K:=E)).mpr away
  exact ⟨1,by rw [scale,map_zpow₀,unit,one_zpow,one_pow]⟩

theorem power {n : ℕ} (scale : 2*β = (p:E)^n)
    (x : J) (sign : powerMap q (θ).toRingHom (χ x) = (χ x)⁻¹) :
    Virtual q (χ x) := by
  apply zpow E h hβ ne (n:=(n:ℤ)) _ x sign
  rw [zpow_natCast,scale]

/-- The required sign follows from negativity on a curve whose chosen
branch is fixed by the conductor involution. -/
theorem negative (hd : (θ).toRingHom d = d) (fix : (θ).toRingHom β = β)
    {x : J} (neg : norm (classMap q (θ).toRingHom hd) 2 x = 1) :
    powerMap q (θ).toRingHom (χ x) = (χ x)⁻¹ := by
  have e : x * classMap q (θ).toRingHom hd x = 1 := by
    simpa only [VariableOrbitProjectKernel.step,VariableOrbitProjectKernel.zero,mul_one] using neg
  rw [←VariableSplitCoverAction.signed_character_map q (θ).toRingHom hd ne ne fix hβ hβ x,
    eq_inv_of_mul_eq_one_right e,map_inv]

#print axioms virtuality
#print axioms zpow
#print axioms power
#print axioms negative

end
end Proofs.Beal.VariableOrbitProjectSupport
