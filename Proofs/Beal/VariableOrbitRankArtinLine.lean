module

public import Proofs.Beal.VariableOrbitArtinLine
import Mathlib.Tactic

/-! # Local splitting after enlargement of the residue field

Use the original embeddings to cover primes of E over q. The embeddings
of the Kummer field may take values in the larger Witt field.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankArtinLine
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient
open VariableWitt
open VariableExclusion (powerClass)
open VariableAwayFields (xi_primitive z_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitMotionSign (rad)
open VariableOrbitWittInclude (ext)
open scoped IsMulCommutative

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
variable (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
local notation "U" => (ZMod p)ˣ
local notation "sm" => small E h hw
local notation "PE" => HeightOneSpectrum (𝓞 E)

include ord in
theorem extension (i : K →+* M) {x : Eˣ} (live : powerClass q x ≠ 1)
    (locs : ∀ d, powerMap q ((ext q i).comp (sm d)) (powerClass q x) = 1)
    (virt : ∀ P : PE, (q:ℤ) ∣ WithZero.log (P.valuation E (x:E))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
      (_ : FiniteDimensional E L) (_ : IsAbelianGalois E L) (_ : Polynomial.IsSplittingField E L (rad q x))
      (τ : Gal(L/E)), Module.finrank E L=q ∧ τ≠1 ∧
      ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  obtain ⟨L,fl,nl,al,fd,ab,split,τ,F,deg,nt,killed,sq⟩ :=
    VariableOrbitArtinField.model (xi_primitive E h) live (fun d => (ext q i).comp (sm d)) locs
  refine ⟨L,fl,nl,al,fd,ab,split,τ,deg,nt,?_⟩
  have away := VariableOrbitRayAway.all_orders deg live killed virt
  let ζ := (xi_primitive E h).toInteger
  have rt (d : U) : sm d (ζ:E) = ξ q K := f_xi E h (primitive hw d.ne_zero)
  apply VariableOrbitRayExtensionIndex.everywhere i sm F sq rt _ away
  apply VariableOrbitRayTraceGlobal.cover sm (xi_primitive E h).toInteger_isPrimitiveRoot hw ord
    rt (z:=(z_primitive E h).toInteger) _ (VariableOrbitRayCanonical.dimension E h)
  exact fun d => VariableOrbitRayResidue.red_z _ _ _ (f_z E h (primitive hw d.ne_zero))

#print axioms extension

end
end Proofs.Beal.VariableOrbitRankArtinLine
