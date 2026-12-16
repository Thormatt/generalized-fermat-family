module

public import Proofs.Beal.VariableOrbitArtinField
public import Proofs.Beal.VariableOrbitRaySmallList
public import Proofs.Beal.VariableOrbitRayTop
import Mathlib.Tactic

/-! # An invisible nonzero class gives an everywhere unramified cyclic extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinLine
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient
open VariableWitt VariableCusp VariableClassAction
open VariableExclusion (powerClass)
open VariableAwayFields (xi z xi_primitive z_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableAwayJointDisk (beta)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTame (gal)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitMotionSign (rad)
open VariableOrbitRaySmallList (Invisible)
open scoped IsMulCommutative

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
local notation "U" => (ZMod p)ˣ
local notation "sm" => small E h hw
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "Cl" => ClassGroup (𝓞 E)
local notation "θ" => VariableAwayFields.j E h
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

include ord in
theorem extension {x : Eˣ} (live : powerClass q x ≠ 1)
    (locs : ∀ d, powerMap q (sm d) (powerClass q x)=1)
    (virt : ∀ P : PE, (q:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
      (_ : FiniteDimensional E L) (_ : IsAbelianGalois E L) (_ : Polynomial.IsSplittingField E L (rad q x))
      (τ : Gal(L/E)), Module.finrank E L=q ∧ τ≠1 ∧
      ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  obtain ⟨L,fl,nl,al,fd,ab,split,τ,F,deg,nt,killed,sq⟩ :=
    VariableOrbitArtinField.model (xi_primitive E h) live sm locs
  refine ⟨L,fl,nl,al,fd,ab,split,τ,deg,nt,?_⟩
  have away := VariableOrbitRayAway.all_orders deg live killed virt
  let i := RingHom.id K
  let t := VariableOrbitWittInclude.ext q i
  have compat (d : U) (u : E) : (t.comp (F d)) (algebraMap E L u) = t (sm d u) :=
    congrArg t (sq d u)
  let ζ := (xi_primitive E h).toInteger
  have rt (d : U) : sm d (ζ:E) = ξ q K := f_xi E h (primitive hw d.ne_zero)
  apply VariableOrbitRayExtensionIndex.everywhere i sm (fun d => t.comp (F d)) compat rt _ away
  apply VariableOrbitRayTraceGlobal.cover sm (xi_primitive E h).toInteger_isPrimitiveRoot hw ord
    rt (z:=(z_primitive E h).toInteger) _ (VariableOrbitRayCanonical.dimension E h)
  exact fun d => VariableOrbitRayResidue.red_z _ _ _ (f_z E h (primitive hw d.ne_zero))

#print axioms extension

end
end Proofs.Beal.VariableOrbitArtinLine
