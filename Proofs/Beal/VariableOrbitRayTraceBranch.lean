module

public import Proofs.Beal.VariableOrbitRayCanonical
public import Proofs.Beal.VariableOrbitRayTraceGlobal
public import Proofs.Beal.VariableOrbitRayOrbitSum
import Mathlib.Tactic

/-! # Canonical embeddings, fixed generator and arithmetic weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTraceBranch
open NumberField VariableAmbient VariableDescent VariableLocalization
open VariableCusp VariableCover VariableCharacter
open VariableAwayAssembly (f f_z f_xi)
open VariableAwayJointDisk (beta)
open VariableSplitWittDisk
open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableExclusion (powerClass)
open VariableSplitAssembly (generator)
open VariableSplitTameCriterion (Admissible)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTraceRow (Principal)
open VariableOrbitRayTraceModel (Weighted)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type*} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
  [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
    (odd : Odd q) (hw : IsPrimitiveRoot w p)
variable {M : Type*} [Field M] [Finite M] [CharP M q]
local notation "U" => (ZMod p)ˣ
variable (i : K →+* M)
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "hi" => hw.map_of_injective i.injective

omit [Algebra (ZMod q) K] in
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

variable [Fact (Odd q)]
section
variable [IsDedekindDomain (Cover q (localCurve p q br (i w)))]
    (V : Eˣ) (hvV : (V:E)=((2*beta E h hv br)⁻¹)^2)
include hvV

omit [Finite K] [CharP K q] [Algebra (ZMod q) K] in
theorem branch :
    χ h br odd hi (generator h br odd hi)=powerMap q (f E h hi) (powerClass q V) :=
  VariableOrbitMotionBranch.character (f E h hi) V (localSquare h br odd hi)
    (localNe h br odd hi) hvV (sign E h hv br odd hi)

theorem branch_fixed :
    powerMap q φ (χ h br odd hi (generator h br odd hi))=χ h br odd hi (generator h br odd hi) := by
  rw [branch E h hv br odd hw i V hvV]
  apply VariableOrbitMotionBranch.fixed
  intro y
  rw [compatible E h hw i,VariableOrbitRayTraceFixed.fixed]
end

/-- The full family of small embeddings may repeat primes. -/
def small (d : U) := f E h (primitive hw d.ne_zero)

/-- Signed admissibility supplies the required orders away from q. -/
theorem weighted (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (recip : Principal p (Module.finrank (ZMod q) K) E)
    {c : PowerClasses q E} (live : c≠1)
    (adm : Admissible q (beta E h hv br) (VariableAwayFields.j E h).toRingHom c) :
    Weighted i (small E h hw) c := by
  obtain ⟨y,rfl,orders⟩ := VariableOrbitRaySigned.signed E h hv br adm
  refine VariableOrbitRayTraceGlobal.weighted (small E h hw)
    (z_primitive E h).toInteger_isPrimitiveRoot (xi_primitive E h).toInteger_isPrimitiveRoot
    hw ord (fun d => f_xi E h (primitive hw d.ne_zero)) ?_
    i (VariableOrbitRayCanonical.dimension E h) recip live (fun Y _ => orders Y)
  intro d
  exact VariableOrbitRayResidue.red_z _ _ _ (f_z E h (primitive hw d.ne_zero))

#print axioms compatible
#print axioms branch
#print axioms branch_fixed
#print axioms weighted

end
end Proofs.Beal.VariableOrbitRayTraceBranch
