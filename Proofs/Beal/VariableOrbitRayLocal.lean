module

public import Proofs.Beal.VariableOrbitRayWitt
public import Proofs.Beal.VariableOrbitMotionDisk
import Mathlib.Tactic

/-! # Transport the split branch class into every enlarged Witt field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayLocal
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
open VariableSplitAssembly (generator)
variable {M : Type*} [Field M] [Finite M] [CharP M q] (i : ZMod q →+* M)
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "φ" => VariableOrbitWittInclude.ext q (frobenius M q)
local notation "hi" => hw.map_of_injective i.injective

theorem compatible (x : E) : f E h hi x=inc (f E h hw x) := by
  let a := f E h hi
  let b := (inc).comp (f E h hw)
  have root := product_primitive E h (z_primitive E h) (xi_primitive E h)
  have eq : a.toRatAlgHom=b.toRatAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    change f E h hi (z E h * xi E h) = inc (f E h hw (z E h * xi E h))
    rw [map_mul,map_mul,f_z,f_xi,f_z,f_xi,map_mul,
      VariableOrbitWittInclude.teich,VariableOrbitWittInclude.root]
  exact DFunLike.congr_fun eq x

variable [Fact (Odd q)] [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (V : Eˣ) (hvV : (V:E)=((2*beta E h hv br)⁻¹)^2)

include hvV in
theorem branch :
    χ h br odd hi (generator h br odd hi)=powerMap q (f E h hi) (powerClass q V) :=
  VariableOrbitMotionBranch.character (f E h hi) V (localSquare h br odd hi)
    (localNe h br odd hi) hvV (sign E h hv br odd hi)

include hvV in
theorem branch_fixed :
    powerMap q φ (χ h br odd hi (generator h br odd hi))=χ h br odd hi (generator h br odd hi) := by
  rw [branch E h hv br odd hw i V hvV]
  exact VariableOrbitMotionDisk.fixed i V (f E h hi) (f E h hw) (compatible E h hw i)

#print axioms compatible
#print axioms branch
#print axioms branch_fixed

end
end Proofs.Beal.VariableOrbitRayLocal
