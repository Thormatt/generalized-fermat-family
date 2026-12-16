module

public import Proofs.Beal.VariableOrbitRankRationalData
public import Proofs.Beal.VariableOrbitRaySmallTests
import Mathlib.Tactic

/-! # Rotation, local division and readings on the Frobenius norm kernels -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalLocal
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
open VariableOrbitProjectKernel (Cyclic)
open VariableSplitThirdChain (D_apply)
open VariableOrbitRankRadical (localMap)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "l" => orderOf (q:ZMod p)
local notation "U" => (ZMod p)ˣ
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "sm" => small E h hw
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
local notation "ρ₀" => rotateClass (d:=β^2) (xi E h) (IsPrimitiveRoot.pow_eq_one (xi_primitive E h))

local notation "ρ" => localRotation E h hw scale
local notation "δ" => delta E h hw scale

section Places

omit [IsDedekindDomain (Cover q (β^2))]

omit ho [Algebra (ZMod q) K] in
theorem orbit (t : U) (x : fiber E h hw scale t) :
    ∏ i ∈ Finset.range q, (ρ t)^[i] x=1 := by
  unfold localRotation
  exact VariableOrbitRankRationalRestrict.orbit _ _ _
    (VariableSplitLambdaCover.class_norm _ _ (primitive E h hw t)) x

include ord ne in
theorem inj (cop : q.Coprime l) (t : U) : Function.Injective (D (ρ t)) := by
  have per : ∀ x, Φ^[l] x=x := by
    rw [ord]
    exact VariableOrbitProjectWittFrob.period q K
  have c := VariableOrbitProjectTwistGlobal.cyclic (localScale scale (sm t))
    ((map_ne_zero (sm t)).mpr ne) (primitive E h hw t) cop per (fix_xi E h hw t)
  unfold localRotation
  exact VariableOrbitRankRationalRestrict.injective _ _ _ c le_rfl

include ord ne in
theorem local_inj (cop : q.Coprime l) : Function.Injective δ := by
  intro x y e
  exact funext fun t => inj E h hw ord ne scale cop t (congrFun e t)

include ord ne in
theorem power (cop : q.Coprime l) : Function.Injective (fun y : ∀ t, fiber E h hw scale t => y^q) := by
  intro x y e
  exact funext fun t => VariableOrbitRankLocal.power q (ρ t) (orbit E h hw scale t)
    (inj E h hw ord ne scale cop t) (congrFun e t)

omit ho [Algebra (ZMod q) K] in
theorem iterate (y : ∀ t, fiber E h hw scale t) (t : U) (j : ℕ) : δ^[j] y t=(D (ρ t))^[j] (y t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (D (ρ t)) ih

omit ho [Algebra (ZMod q) K] in
theorem image (y : ∀ t, fiber E h hw scale t) : ∃ z, δ^[q-1] z=y^q := by
  have ex (t : U) : ∃ z, (D (ρ t))^[q-1] z=(y t)^q :=
    (VariableOrbitRankLocal.image q (ρ t) (orbit E h hw scale t) _).mp ⟨y t,rfl⟩
  choose z hz using ex
  exact ⟨z,funext fun t => (iterate E h hw scale z t _).trans (hz t)⟩

omit [Algebra (ZMod q) K] in
theorem ann (y : ∀ t, fiber E h hw scale t) : read E h hw ne scale y ^ q=1 :=
  funext fun t => VariableKernel.classes_exponent (read E h hw ne scale y t)

omit [Algebra (ZMod q) K] in
theorem invisible (y : ∀ t, fiber E h hw scale t) : read E h hw ne scale (δ y)=1 := by
  funext t
  rw [read_apply]
  change signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne)
    ((y t).val / rotateClass (sm t (xi E h)) (primitive E h hw t).pow_eq_one (y t).val) = 1
  rw [map_div,VariableSplitTorsion.invariant _ (primitive E h hw t) rfl
    ((map_ne_zero (sm t)).mpr ne),div_self']

end Places

omit ho [Algebra (ZMod q) K] in
theorem commute (z : core E h scale) :
    localize E h hw scale (D (rotation E h scale) z)=δ (localize E h hw scale z) := by
  funext t
  apply Subtype.ext
  rw [localize_apply]
  change specialize E h hw t (z.val/ρ₀ z.val) = specialize E h hw t z.val /
    rotateClass (sm t (xi E h)) (primitive E h hw t).pow_eq_one (specialize E h hw t z.val)
  rw [map_div]
  exact congrArg (_ / ·) (rotate_commutes q (sm t) (map_pow (sm t) β 2) (xi E h)
    (xi_primitive E h).pow_eq_one (sm t (xi E h)) (primitive E h hw t).pow_eq_one rfl z.val)

omit [Algebra (ZMod q) K] in
theorem reading (z : core E h scale) (t : U) :
    read E h hw ne scale (localize E h hw scale z) t =
      powerMap q (sm t) (chi E h ne scale z) :=
  (VariableOrbitProjectTwistGlobal.character ne (sm t) z.val).symm

omit [Algebra (ZMod q) K] in
theorem line (z : core E h scale) (y : ∀ t, fiber E h hw scale t) (e : localize E h hw scale z=δ y) :
    localMap E h hw (RingHom.id K) (powerMap q σ₀ (chi E h ne scale z)) =
      localMap E h hw (RingHom.id K) (chi E h ne scale z) := by
  funext t
  let f := VariableOrbitWittInclude.ext q (RingHom.id K)
  have ext (c : PowerClasses q E) :
      localMap E h hw (RingHom.id K) c t=powerMap q f (powerMap q (sm t) c) := by
    obtain ⟨u,rfl⟩ := VariableOrbitInflation.onto c
    rfl
  have van : powerMap q (sm t) (chi E h ne scale z)=1 := by
    rw [←reading E h hw ne scale,e,invisible E h hw ne scale]
    rfl
  rw [ext,ext,←VariableOrbitRaySmallTests.equivariance E h hw gen t,van,map_one]

#print axioms local_inj
#print axioms power
#print axioms image
#print axioms commute
#print axioms reading
#print axioms line

end
end Proofs.Beal.VariableOrbitRankRationalLocal
