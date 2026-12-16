module

public import Proofs.Beal.VariableOrbitRankPositiveGroup
public import Proofs.Beal.VariableOrbitRankNegativeDivision
public import Proofs.Beal.VariableOrbitRankPositiveKernel
import Mathlib.Tactic

/-! # Global division and signed values on the invariant subgroup with an anti-invariant branch -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPositiveDivision
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableOrbitRankPositiveGroup
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankRationalRestrict (preserves)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} [IsDedekindDomain (Cover q (β^2))] (ne : β≠0)
    (hj : VariableAwayFields.j E h β = -β) (hs : gal h E gen β = β)
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))
local notation "A" => ClassGroup (Cover q (β^2))

open VariableOrbitRankNegativeDivision (Virtuality)
open VariableOrbitProjectKernel (Cyclic)

include ne in
theorem positive : Cyclic q 2 ρ₀ (theta E h hj)⁻¹ :=
  VariableOrbitRankPositiveKernel.cyclic θ (neg_square θ hj) rfl ne _ (xi_primitive E h)
    hj (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one)
    (VariableOrbitRaySigned.involutive E h)

theorem sign (z : core E h hj) : powerMap q θ (chi E h ne hj z)=(chi E h ne hj z)⁻¹ := by
  have fix := (fixed_iff E h hj _).mp z.property
  have e := VariableSplitCoverAction.signed_character_map q θ (neg_square θ hj)
    ne (neg_ne_zero.mpr ne) hj rfl (neg_sq β) z.val
  change signedCharacter q (neg_sq β) (neg_ne_zero.mpr ne) (theta E h hj z.val) = _ at e
  rw [fix] at e
  exact e.symm.trans (VariableSplitCoverAction.signed_neg q ne rfl z.val)

theorem signed (virt : Virtuality E h ne) (z : core E h hj) :
    Virtual q (chi E h ne hj z) ∧ powerMap q θ (chi E h ne hj z)=(chi E h ne hj z)⁻¹ :=
  ⟨virt z.val (sign E h ne hj z),sign E h ne hj z⟩

theorem tame_action (z : core E h hj) :
    chi E h ne hj (sigma E h gen hj hs z) = powerMap q σ₀ (chi E h ne hj z) :=
  VariableSplitCoverAction.signed_character_map q σ₀ (square σ₀ hs) ne ne hs rfl rfl z.val

theorem zero {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p) (base : VariableQuotient.NoInvertedClasses q B)
    (virt : Virtuality E h ne) (x : source E h gen hj hs) :
    chi E h ne hj (inc E h gen hj hs x) = 1 := by
  obtain ⟨vir,sign⟩ := signed E h ne hj virt (inc E h gen hj hs x)
  refine VariableOrbitProjectZero.fixed E h hv gen base vir sign ?_
  rw [← tame_action E h gen ne hj hs,fixed_source]

theorem invariant (z : core E h hj) :
    chi E h ne hj (rotation E h hj z) = chi E h ne hj z :=
  VariableSplitTorsion.invariant _ (xi_primitive E h) rfl ne z.val

omit ho in
theorem cross (z : core E h hj) :
    sigma E h gen hj hs (rotation E h hj z) =
      (rotation E h hj)^[g] (sigma E h gen hj hs z) := by
  apply Subtype.ext
  have e := VariableOrbitRankRationalRestrict.iterate (core E h hj) ρ₀
    (preserves (commute_inv (signed_rotation E h hj)) 2) (sigma E h gen hj hs z) g
  exact (VariableSplitTameWeight.action (xi E h) (xi_primitive E h) g σ₀ (square σ₀ hs)
    (VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one) z.val).trans e.symm

include ne in
theorem injective : Function.Injective (D (rotation E h hj)) :=
  VariableOrbitRankRationalRestrict.injective _ _ _ (positive E h ne hj) le_rfl

theorem divide (z : core E h hj) (triv : chi E h ne hj z=1) :
    ∃ y, z=D (rotation E h hj) y := by
  obtain ⟨y,neg,eq⟩ := VariableOrbitRankPositiveKernel.divide _ (xi_primitive E h) rfl ne
    θ (neg_square θ hj) (positive E h ne hj) z.val z.property triv
  exact ⟨⟨y,neg⟩,Subtype.ext eq.symm⟩

omit ho in
theorem orbit (z : core E h hj) :
    ∏ n ∈ Finset.range q, (rotation E h hj)^[n] z = 1 :=
  VariableOrbitRankRationalRestrict.orbit _ _ _
    (VariableSplitLambdaCover.class_norm (β^2) _ (xi_primitive E h)) z

#print axioms positive
#print axioms sign
#print axioms signed
#print axioms tame_action
#print axioms zero
#print axioms cross
#print axioms injective
#print axioms divide
#print axioms orbit

end
end Proofs.Beal.VariableOrbitRankPositiveDivision
