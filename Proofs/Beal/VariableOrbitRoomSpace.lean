module

public import Proofs.Beal.VariableOrbitRoomImages
public import Proofs.Beal.VariableOrbitRankIdeal
import Mathlib.Tactic

/-! # Galois stability of the signed tame-fixed virtual classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRoomImages (space)
open IsCyclotomicExtension.Rat (galEquivZMod)

/-- Transport a qth root of the fractional principal ideal, then read
the divisibility of the translated valuation at every finite prime. -/
theorem virtual {E : Type*} [Field E] [NumberField E] {q : ℕ} [NeZero q]
    (σ : E ≃+* E) {c : PowerClasses q E} (hc : Virtual q c) :
    Virtual q (powerMap q σ.toRingHom c) := by
  obtain ⟨_,x,I,rfl,_,eq⟩ := VariableOrbitRankIdeal.realize hc
  let y := Units.map σ.toMonoidHom x
  refine ⟨y,rfl,fun P => ?_⟩
  have t := congrArg (FractionalIdeal.count E P) (VariableOrbitRayQuotientAction.transport σ eq)
  rw [FractionalIdeal.count_pow, VariableQuotient.principal_count P
    ((map_ne_zero_iff σ σ.injective).mpr x.ne_zero)] at t
  apply dvd_neg.mp
  change (q:ℤ) ∣ -WithZero.log (P.valuation E (σ (x:E)))
  rw [← t]
  exact dvd_mul_right _ _

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)

private theorem commute (_h : VariableAwayFields.Range p q)
    (σ : Gal(E/ℚ)) (ρ : E ≃+* E) (c : PowerClasses q E) :
    powerMap q ρ.toRingHom (powerMap q σ.toRingEquiv.toRingHom c) =
      powerMap q σ.toRingEquiv.toRingHom (powerMap q ρ.toRingHom c) := by
  have ab : ρ.toRatAlgEquiv * σ = σ * ρ.toRatAlgEquiv := by
    apply (galEquivZMod (p*q) E).injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  have compose (s t : Gal(E/ℚ)) :
      powerMap q s.toRingEquiv.toRingHom (powerMap q t.toRingEquiv.toRingHom c) =
        powerMap q (s*t).toRingEquiv.toRingHom c := by
    obtain ⟨_,rfl⟩ := QuotientGroup.mk'_surjective (VariableCover.powers q E) c
    rfl
  exact (compose ρ.toRatAlgEquiv σ).trans (ab.symm ▸ (compose σ ρ.toRatAlgEquiv).symm)

/-- All rational automorphisms preserve both signs simultaneously. -/
theorem mem (σ : E ≃ₐ[ℚ] E) {c : PowerClasses q E} (hc : c ∈ space E h) :
    powerMap q σ.toRingEquiv.toRingHom c ∈ space E h := by
  obtain ⟨v,neg,fix⟩ := (VariableOrbitRoomImages.mem E h c).mp hc
  refine (VariableOrbitRoomImages.mem E h _).mpr ⟨virtual σ.toRingEquiv v,?_,?_⟩
  · rw [commute E h σ,neg,map_inv]
  · rw [commute E h σ,fix]

#print axioms virtual
#print axioms mem

end
end Proofs.Beal.VariableOrbitRoomSpace
