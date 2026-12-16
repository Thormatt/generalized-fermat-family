module

public import Proofs.Beal.VariableOrbitProjectTwistField
public import Proofs.Beal.VariableOrbitProjectTwistProfile
public import Proofs.Beal.VariableOrbitProjectEmbeddings
import Mathlib.Tactic

/-! # Projected obstruction from Witt lifts at a conductor-scaled parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistPlaces
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

open NumberField VariableCover VariableLocalization VariableAmbient
open VariableOrbitProjectTwistGlobal (localScale square)
open VariableSplitThirdChain (D)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTame (gal)
open VariableOrbitCompositeKill (Table)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)
    {β : E} {n : ℕ} [IsDedekindDomain (Cover q (β^2))]
    (ne : β≠0) (scale : 2*β=(p:E)^n)
local notation "sm" => VariableOrbitRayTraceBranch.small E h hw
local notation "θ" => RingEquiv.toRingHom (VariableAwayFields.j E h)
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "J₀" => ClassGroup (Cover q (β^2))
local notation "j₀" => classMap q θ (square scale θ)
local notation "Φ" => VariableOrbitWittInclude.ext q (frobenius K q)
local notation "φ₀" => VariableOrbitProjectEmbeddings.ψ E h

include hv ord recip detect in
theorem obstruction (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    (cop : q.Coprime (orderOf (q:ZMod p))) {m : ℕ}
    (P : J₀) (neg : j₀ P=P⁻¹) (fix : classMap q σ₀ (square scale σ₀) P=P)
    (lifts : ∀ t : (ZMod p)ˣ,
      letI := cover_dedekind q (pow_ne_zero 2 ((map_ne_zero (sm t)).mpr ne))
      ∃ U R : ClassGroup (Cover q ((sm t β)^2)),
      U^(q^m:ℕ)=classMap q (sm t) (map_pow (sm t) β 2) P / R ∧ R^2=1 ∧
      VariableSplitSigned.signedCharacter q (β:=sm t β) rfl ((map_ne_zero (sm t)).mpr ne)
        (D (classMap q Φ (square (localScale scale (sm t)) Φ)) (U^2))≠1) : False := by
  have cp : q.Coprime (Module.finrank (ZMod q) K) := ord ▸ cop
  have cj : Function.Commute φ₀ θ := VariableOrbitProjectEmbeddings.sign E h
  have ct : Function.Commute φ₀ σ₀ := VariableOrbitProjectEmbeddings.tame E h gen
  apply VariableOrbitProjectTwistField.contradiction E h hv hw ord gen recip detect ne scale
    base table (m:=m) (D (classMap q φ₀ (square scale φ₀)) (P^2))
    (VariableOrbitProjectTwistProfile.negative scale cj neg)
    (VariableOrbitProjectTwistProfile.positive scale ct fix)
  intro t
  let _ := cover_dedekind q (pow_ne_zero 2 ((map_ne_zero (sm t)).mpr ne))
  exact VariableOrbitProjectTwistProfile.projected (f:=sm t) (j:=θ) (φ:=φ₀) (ψ:=Φ)
    scale ne (xi_primitive E h)
    (VariableOrbitProjectTwistField.negative E h ne scale) cp
    (VariableOrbitProjectEmbeddings.period E h ord) (VariableOrbitProjectEmbeddings.fix E h)
    cj.symm (VariableOrbitProjectEmbeddings.semiconj E h hw t)
    (VariableOrbitProjectWittFrob.period q K) P (lifts t)

#print axioms obstruction

end
end Proofs.Beal.VariableOrbitProjectTwistPlaces
