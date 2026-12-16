module

public import Proofs.Beal.VariableOrbitRankRationalRestrict
public import Proofs.Beal.VariableOrbitRankRationalRoots
public import Proofs.Beal.VariableOrbitRankSpecialize
public import Proofs.Beal.VariableOrbitProjectTwistField
import Mathlib.Tactic

/-! # Global and local rank data on the rational twist -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalData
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
open VariableOrbitRankRationalRestrict (restrict preserves both Reduced)
open VariableOrbitRankEligible (Data)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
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
theorem signed_rotation : Function.Commute ρ₀ (theta E h scale) :=
  fun x => (rotate_commutes q θ (square scale θ) (xi E h) (xi_primitive E h).pow_eq_one
    (xi E h) (xi_primitive E h).pow_eq_one
    (VariableAwayFields.j_xi E h (xi_primitive E h).pow_eq_one) x).symm

omit ho in
theorem frob_rotation : Function.Commute ρ₀ (frob E h scale) :=
  fun x => (rotate_commutes q (ψ E h) (square scale _) (xi E h) (xi_primitive E h).pow_eq_one
    (xi E h) (xi_primitive E h).pow_eq_one (VariableOrbitProjectEmbeddings.fix E h) x).symm

omit ho in
theorem actions (f s : E →+* E) :
    Function.Commute (classMap q f (square scale f)) (classMap q s (square scale s)) :=
  semiconj (square scale f) (square scale s) (square scale s)
    (VariableOrbitRankRationalPoints.commute (p:=p) (q:=q) E f s)

def rotation : core E h scale →* core E h scale :=
  restrict _ ρ₀ (both (signed_rotation E h scale) (frob_rotation E h scale) l)

def sigma : core E h scale →* core E h scale :=
  restrict _ (tame E h gen scale) (both (actions E scale σ₀ θ)
    (actions E scale σ₀ (ψ E h)) l)

def chi : core E h scale →* PowerClasses q E :=
  (signedCharacter q (β:=β) rfl ne).comp (core E h scale).subtype

variable [∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((small E h hw t β)^2))]

omit ho [Algebra (ZMod q) K] [IsDedekindDomain (Cover q (β^2))] in
theorem fix_xi (t : U) : Φ (sm t (xi E h))=sm t (xi E h) :=
  (VariableOrbitProjectEmbeddings.semiconj E h hw t _).symm.trans
    (congrArg (sm t) (VariableOrbitProjectEmbeddings.fix E h))

omit ho [Algebra (ZMod q) K] [IsDedekindDomain (Cover q (β^2))] in
theorem primitive (t : U) : IsPrimitiveRoot (sm t (xi E h)) q :=
  (xi_primitive E h).map_of_injective (sm t).injective

def localRotation (t : U) : fiber E h hw scale t →* fiber E h hw scale t :=
  restrict _ (rotateClass (sm t (xi E h)) (primitive E h hw t).pow_eq_one)
    (preserves (φ:=place E h hw scale t) (fun x =>
      (rotate_commutes q Φ (square (localScale scale (sm t)) Φ)
        (sm t (xi E h)) (primitive E h hw t).pow_eq_one
        (sm t (xi E h)) (primitive E h hw t).pow_eq_one (fix_xi E h hw t) x).symm) l)

def delta : (∀ t, fiber E h hw scale t) →* (∀ t, fiber E h hw scale t) :=
  MonoidHom.pi fun t => (D (localRotation E h hw scale t)).comp (Pi.evalMonoidHom _ t)

def data : Data (source E h gen scale) (core E h scale) (∀ t, fiber E h hw scale t)
    (Reduced q (source E h gen scale)) (PowerClasses q E) (U → PowerClasses q (T q K)) where
  inc := includeSource E h gen scale
  red := VariableOrbitRankRationalRestrict.red q _
  ρ := rotation E h scale
  σ := sigma E h gen scale
  χ := chi E h ne scale
  ι := localize E h hw scale
  δ := delta E h hw scale
  T := powerMap q σ₀
  R := VariableOrbitRankRadical.localMap E h hw (RingHom.id K)

#print axioms data
#print axioms frob_rotation
#print axioms actions
#print axioms primitive

end
end Proofs.Beal.VariableOrbitRankRationalData
