module

public import Proofs.Beal.VariableOrbitRayTame
public import Proofs.Beal.VariableOrbitRayFamily
import Mathlib.Tactic

/-! # The canonical curve and point difference are fixed by the tame action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayCurve
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableWitt VariableAmbient VariableDescent VariableLocalization
open VariableRealFactor VariableSubstitution VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f real real_compat embed f_embed integers)
open VariableAwayJointDisk (curve beta beta_square scalar)
open VariableSplitWitt (disk TestAt origin)
open VariableSplitWittDisk
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {w : ZMod q}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)


open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableExclusion (powerClass)
open IsDedekindDomain
open VariableSplitTameCriterion (Admissible)
local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br

open VariableOrbitRayTame (delta gal delta_eq)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "σ₀" => gal h E gen
local notation "δ₀" => delta h E gen
local notation "k₀" => VariableAwayFields.k E h
local notation "ι₀" => algebraMap (VariableAwayFields.k E h) E

omit [IsCMField B] in
theorem tame_embed (y : B) : σ₀ (embed E h hv y)=embed E h hv y := by
  have eq : ((gal h E gen).toRingEquiv.toRingHom.comp (embed E h hv)).toRatAlgHom =
      (embed E h hv).toRatAlgHom := by
    apply (hv.powerBasis ℚ).algHom_ext
    rw [hv.powerBasis_gen ℚ]
    exact VariableOrbitRayTame.fix h gen E (VariableAwayJointDisk.root E h hv).pow_eq_one
  exact DFunLike.congr_fun eq y

theorem tame_real (a : F B) : δ₀ (real E h hv a)=real E h hv a := by
  apply (ι₀).injective
  rw [delta_eq,real_compat,tame_embed]

theorem sd : δ₀ (curve E h hv br)=curve E h hv br := tame_real E h hv gen _

theorem tame_beta : σ₀ β₀=β₀ := by
  have hs : σ₀ (scalar E h hv br)=scalar E h hv br := by
    unfold scalar
    rw [←delta_eq,tame_real]
  rw [beta,map_mul,hs,map_div₀,map_sub,map_add,map_one,tame_embed]

variable {P P₀ : Option (F B × F B)} {a b : ℤ}
theorem fixed_point {e : F B} [IsDedekindDomain (Cover q (real E h hv e))]
    (onP : OnCurve q e P) :
    classMap q δ₀ (tame_real E h hv gen e) (globalPointClass (real E h hv) onP) =
      globalPointClass (real E h hv) onP := by
  cases P with
  | none =>
    change classMap q δ₀ (tame_real E h hv gen e) 1=1
    exact map_one _
  | some pt =>
    obtain ⟨x,y⟩ := pt
    change x^q=y^2-e at onP
    have hc : (real E h hv x)^q=(real E h hv y)^2-real E h hv e := by
      rw [←map_pow,onP,map_sub,map_pow]
    exact point_class_map q δ₀ (tame_real E h hv gen e) _ _ hc _ _ hc
      (tame_real E h hv gen x) (tame_real E h hv gen y)

variable [IsDedekindDomain (Cover q (curve E h hv br))]
theorem fixed (global : Global hv q a b br P P₀) :
    let X := globalPointClass (real E h hv) (global.onCurve odd).1 /
      globalPointClass (real E h hv) (global.onCurve odd).2
    classMap q δ₀ (sd E h hv br gen) X=X := by
  dsimp only
  rw [map_div,fixed_point,fixed_point]

#print axioms tame_beta
#print axioms fixed

end
end Proofs.Beal.VariableOrbitRayCurve
