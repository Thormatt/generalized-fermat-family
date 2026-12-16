module

public import Proofs.Beal.VariableOrbitRayCurve
public import Proofs.Beal.VariableOrbitWittAction
import Mathlib.Tactic

/-! # Local realization of the tame cyclotomic automorphism -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAction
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

open VariableOrbitWittAction (power power_base power_root power_Z)
variable {M : Type} [Field M] [Finite M] [CharP M q] {y : M} (hy : IsPrimitiveRoot y p)
local notation "tame" => power q M g (VariableOrbitRayTame.coprime gen)

theorem compat (x : E) : f E h hy (σ₀ x)=tame (f E h hy x) := by
  let a := (f E h hy).comp (gal h E gen).toRingEquiv.toRingHom
  let b := (tame).comp (f E h hy)
  have root := product_primitive E h (z_primitive E h) (xi_primitive E h)
  have eq : a.toRatAlgHom=b.toRatAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    change f E h hy (σ₀ (z E h * xi E h))=tame (f E h hy (z E h * xi E h))
    rw [map_mul,VariableOrbitRayTame.fix h gen E (z_primitive E h).pow_eq_one,
      VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one,map_mul,map_pow,map_mul,
      f_z,f_xi,map_mul,power_Z,power_root]
  exact DFunLike.congr_fun eq x

theorem local_fixed : tame (localBeta h br odd hy)=localBeta h br odd hy :=
  power_base q M g (VariableOrbitRayTame.coprime gen) _

#print axioms compat
#print axioms local_fixed

end
end Proofs.Beal.VariableOrbitRayAction
