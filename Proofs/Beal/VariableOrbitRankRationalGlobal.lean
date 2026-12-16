module

public import Proofs.Beal.VariableOrbitRankRationalData
public import Proofs.Beal.VariableOrbitClassInput
import Mathlib.Tactic

/-! # Global division and virtuality on the rational norm kernels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalGlobal
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableCover VariableLocalization VariableAmbient
open VariableOrbitRankRationalRoots
open VariableOrbitProjectTwistGlobal (fixed square localScale semiconj)
open VariableOrbitProjectEmbeddings (ψ)
open VariableOrbitRayTraceBranch (small)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableSplitThirdChain (D)
open VariableSplitSigned (signedCharacter)
open VariableOrbitRankRationalData
open VariableOrbitProjectZero (Virtual)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankGlobal (Division)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "l" => orderOf (q:ZMod p)
local notation "U" => (ZMod p)ˣ
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "sm" => small E h hw
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))

omit ho in
theorem fixed_source (x : source E h gen scale) :
    sigma E h gen scale (includeSource E h gen scale x) = includeSource E h gen scale x :=
  Subtype.ext x.property.2

theorem signed (z : core E h scale) : Virtual q (chi E h ne scale z) ∧
    powerMap q θ (chi E h ne scale z)=(chi E h ne scale z)⁻¹ := by
  have s := VariableOrbitProjectSupport.negative E h rfl ne (square scale θ)
    (fixed scale θ) (x:=z.val) z.property.1
  exact ⟨VariableOrbitProjectSupport.power E h rfl ne scale z.val s,s⟩

theorem tame_action (z : core E h scale) :
    chi E h ne scale (sigma E h gen scale z)=powerMap q σ₀ (chi E h ne scale z) :=
  (VariableOrbitProjectTwistGlobal.action scale ne σ₀ z.val).symm

include hv in
theorem zero {L : ℕ → ℕ} (base : Certificate q (-1:U) L) (x : source E h gen scale) :
    chi E h ne scale (includeSource E h gen scale x)=1 := by
  obtain ⟨virt,sign⟩ := signed E h ne scale (includeSource E h gen scale x)
  refine VariableOrbitProjectZero.fixed E h hv gen
    (VariableOrbitClassInput.of_inverse hv h.odd ho.out base) virt sign ?_
  rw [←tame_action E h gen ne scale,fixed_source]

theorem invariant (z : core E h scale) :
    chi E h ne scale (rotation E h scale z) = chi E h ne scale z :=
  VariableSplitTorsion.invariant _ (xi_primitive E h) rfl ne z.val

omit ho in
theorem cross (z : core E h scale) :
    sigma E h gen scale (rotation E h scale z) =
      (rotation E h scale)^[g] (sigma E h gen scale z) := by
  apply Subtype.ext
  have e := VariableOrbitRankRationalRestrict.iterate (core E h scale) ρ₀
    (VariableOrbitRankRationalRestrict.both (signed_rotation E h scale)
      (frob_rotation E h scale) l) (sigma E h gen scale z) g
  exact (VariableSplitTameWeight.action (xi E h) (xi_primitive E h) g σ₀ (square scale σ₀)
    (VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one) z.val).trans e.symm

include ne in
theorem injective : Function.Injective (D (rotation E h scale)) :=
  VariableOrbitRankRationalRestrict.injective _ _ _
    (VariableOrbitProjectTwistField.negative E h ne scale) inf_le_left

theorem divide (z : core E h scale) (triv : chi E h ne scale z=1) :
    ∃ y, z=D (rotation E h scale) y := by
  have cy := VariableOrbitProjectTwistField.negative E h ne scale
  obtain ⟨y,neg,eq⟩ := VariableOrbitProjectRamified.divide _ (xi_primitive E h) rfl ne
    θ (square scale θ) cy z.val z.property.1 triv
  have nf := VariableOrbitRankRationalRestrict.recover cy (actions E scale θ (ψ E h))
    (frob_rotation E h scale) l neg (by rw [eq]; exact z.property.2)
  exact ⟨⟨y,neg,nf⟩,Subtype.ext eq.symm⟩

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]

omit [Algebra (ZMod q) K] in
theorem division : Division (data E h hw gen ne scale) q where
  inc_inj := fun _ _ e => Subtype.ext (congrArg (fun z : core E h scale => z.val) e)
  full z e := VariableOrbitRankRationalNorm.full (theta E h scale) (frob E h scale) l
    (tame E h gen scale) (x:=z) (congrArg Subtype.val e)
  kill := VariableOrbitRankRationalRestrict.kill q
  norm := VariableOrbitRankRationalRestrict.orbit (core E h scale) ρ₀
    (VariableOrbitRankRationalRestrict.both (signed_rotation E h scale)
      (frob_rotation E h scale) l)
    (VariableSplitLambdaCover.class_norm (β^2) _ (xi_primitive E h))
  divide := divide E h ne scale

#print axioms signed
#print axioms zero
#print axioms cross
#print axioms injective
#print axioms division

end
end Proofs.Beal.VariableOrbitRankRationalGlobal
