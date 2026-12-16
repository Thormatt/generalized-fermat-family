module

public import Proofs.Beal.VariableOrbitShiftInvariant
public import Proofs.Beal.VariableOrbitShiftReflect
public import Proofs.Beal.VariableOrbitShiftVirtual
public import Proofs.Beal.VariableOrbitCompositeBridge
public import Proofs.Beal.VariableOrbitRayAuxArtin
import Mathlib.Tactic

/-! # Rule out real locally trivial classes from the final real row -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftVanish
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitRaySlopeCharacter (aut)
open VariableOrbitCompositeProjection (pair spec)
open VariableAwayFields (embed xi_primitive z_primitive)
open IsCyclotomicExtension.Rat
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ
local notation "Cl" => ClassGroup (𝓞 E)
local notation "π₀" => pair h.ne.symm
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000
open VariableOrbitBernoulliFinite (row)
open VariableOrbitShiftRealCoefficient (C)
open Finset Multiplicative
open VariableCover VariableLocalization VariableAmbient VariableWitt VariableCusp
open VariableExclusion (powerClass)
open VariableAwayFields (xi)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitShiftVirtual (cl image)
open VariableRealFactor (O F)
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p)
variable {B : Type} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    (f : B →+* E) {u : O B} (nu : u≠0)
set_option maxHeartbeats 4200000

omit hq [NumberField E] [NumberField B] [IsCMField B] in
theorem fixed (σ : E ≃+* E) (fix : σ (f (algebraMap (O B) B u))=f (algebraMap (O B) B u)) :
    powerMap q σ.toRingHom (cl q f nu)=cl q f nu :=
  congrArg (powerClass q) (show Units.map σ.toRingHom.toMonoidHom (image f nu)=image f nu from
    Units.ext fix)

theorem real :
    powerMap q (aut E (π₀ (-1,1))).toRingHom (cl q f nu)=cl q f nu := by
  rw [VariableOrbitCompositeBridge.inversion]
  apply fixed
  change VariableAwayFields.j E h (f ((u : F B) : B))=f ((u : F B) : B)
  rw [VariableAwayFields.restrict E h f,IsCMField.complexConj_apply_eq_self]

omit [IsCMField B] in
theorem tame (v : V) :
    powerMap q (aut E (π₀ (1,v))).toRingHom (cl q f nu)=cl q f nu := by
  apply fixed
  have hz := IsCyclotomicExtension.zeta_spec p ℚ B
  have eq : ((aut E (π₀ (1,v))).toRingHom.comp f).toRatAlgHom=f.toRatAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    rw [hz.powerBasis_gen ℚ]
    change aut E (π₀ (1,v)) (f _) = f _
    rw [VariableOrbitShiftRestrict.left E h 1 v (hz.map_of_injective f.injective).pow_eq_one,
      Units.val_one,ZMod.val_one,pow_one]
  exact DFunLike.congr_fun eq _

theorem vanish (laws : Laws) (large : 2<q) (odd : Odd q) (cop : (p:ZMod q)≠1)
    (cp : q.Coprime (p-1))
    (dvd : row p q (q-1) ∣ VariableOrbitUniversalAlgebra.P p q)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (hu : VariableOrbitRayAuxDirect.Virtual q u)
    (locs : ∀ d, powerMap q (small E h hw d) (cl q f nu)=1) : cl q f nu=1 := by
  by_contra live
  obtain ⟨χ,⟨D,ne⟩,ev⟩ := VariableOrbitShiftReflect.character E h hw ord laws.artin laws.detect
    live (VariableOrbitShiftVirtual.virtual f nu hu) locs
  apply ne
  apply VariableOrbitShiftInvariant.trivial E h large odd cop cp dvd χ _ _ D
  · intro X
    have eq := ev (aut E (π₀ (-1,1))) 1 (by
      rw [pow_one,VariableOrbitCompositeBridge.inversion E h,VariableAwayFields.j_xi E h
        (xi_primitive E h).pow_eq_one]) (real E h f nu) X
    rwa [pow_one] at eq
  · exact fun v => ev _ _ (VariableOrbitShiftRestrict.right E h 1 v
      (xi_primitive E h).pow_eq_one) (tame E h f nu v)

#print axioms real
#print axioms tame
#print axioms vanish

end
end Proofs.Beal.VariableOrbitShiftVanish
