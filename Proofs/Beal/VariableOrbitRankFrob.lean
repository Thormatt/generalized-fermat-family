module

public import Proofs.Beal.VariableOrbitArtinTransport
import Mathlib.Tactic

/-! # Arithmetic Frobenius along an arbitrary embedded Galois subfield

Contraction gives the arithmetic congruence without any ramification
hypothesis. To identify the automorphism, unramifiedness is required
only at the contracted prime of the subfield.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankFrob
noncomputable section
open NumberField IsDedekindDomain
open scoped IsMulCommutative
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {E L F : Type} [Field E] [Field L] [Field F] [Algebra E L] [Algebra E F]
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "PL" => HeightOneSpectrum (𝓞 L)
local notation "PF" => HeightOneSpectrum (𝓞 F)
local notation "frL" => arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E)
local notation "frF" => arithFrobAt (S:=𝓞 F) (𝓞 E) Gal(F/E)

def contract (j : L →ₐ[E] F) (Q : PF) : PL :=
  let _ : Algebra L F := j.toRingHom.toAlgebra
  Q.under (𝓞 L)

theorem under (j : L →ₐ[E] F) (Q : PF) :
    (contract j Q).asIdeal.under (𝓞 E) = Q.asIdeal.under (𝓞 E) := by
  let _ : Algebra L F := j.toRingHom.toAlgebra
  let _ : IsScalarTower E L F := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  change (Q.asIdeal.under (𝓞 L)).under (𝓞 E) = _
  exact Ideal.under_under Q.asIdeal

theorem contract_liesOver (j : L →ₐ[E] F) (Q : PF) {P : PE}
    (h : Q.asIdeal.LiesOver P.asIdeal) : (contract j Q).asIdeal.LiesOver P.asIdeal :=
  ⟨h.over.trans (under j Q).symm⟩

variable [NumberField E] [NumberField L] [NumberField F]
    [FiniteDimensional E L] [FiniteDimensional E F] [IsGalois E F]

section
variable [IsGalois E L]

theorem local_restrict (j : L →ₐ[E] F) (Q : PF) (x : L)
    (ur : Algebra.IsUnramifiedAt (𝓞 E) (contract j Q).asIdeal) :
    frF Q.asIdeal (j x) = j (frL (contract j Q).asIdeal x) := by
  let _ : Algebra L F := j.toRingHom.toAlgebra
  let _ : IsScalarTower E L F := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let σ := frF Q.asIdeal
  let τ := σ.restrictNormal L
  have compat (z : 𝓞 L) : algebraMap (𝓞 L) (𝓞 F) (τ • z) =
      σ • (algebraMap (𝓞 L) (𝓞 F) z) := RingOfIntegers.ext (σ.restrictNormal_commutes L (z:L))
  have act : IsArithFrobAt (𝓞 E) τ (contract j Q).asIdeal := by
    intro z
    rw [under]
    change algebraMap (𝓞 L) (𝓞 F) (τ • z -
      z ^ Nat.card (𝓞 E ⧸ Q.asIdeal.under (𝓞 E))) ∈ Q.asIdeal
    rw [map_sub,map_pow,compat]
    exact IsArithFrobAt.arithFrobAt (𝓞 E) Gal(F/E) Q.asIdeal _
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  let _ : FaithfulSMul Gal(L/E) (𝓞 L) := IsGaloisGroup.faithful (𝓞 E)
  have eq := (IsArithFrobAt.arithFrobAt (𝓞 E) Gal(L/E) (contract j Q).asIdeal).eq_of_isUnramifiedAt
    act (contract j Q).asIdeal.primeCompl_le_nonZeroDivisors
  have ident : frL (contract j Q).asIdeal = τ :=
    eq_of_smul_eq_smul fun z : 𝓞 L => DFunLike.congr_fun eq z
  rw [ident]
  exact (σ.restrictNormal_commutes L x).symm

theorem restrict (j : L →ₐ[E] F) (Q : PF) (x : L)
    (ur : ∀ P : PL, Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal) :
    frF Q.asIdeal (j x) = j (frL (contract j Q).asIdeal x) :=
  local_restrict j Q x (ur _)

end

theorem abelian [IsAbelianGalois E L] (j : L →ₐ[E] F) (Q : PF) (x : L)
    (ur : ∀ P : PL, Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal)
    {P : PE} {W : PL} (hQ : Q.asIdeal.LiesOver P.asIdeal) (hW : W.asIdeal.LiesOver P.asIdeal) :
    frF Q.asIdeal (j x) = j (frL W.asIdeal x) := by
  have pair : frL (contract j Q).asIdeal = frL W.asIdeal := by
    apply isConj_iff_eq.mp
    exact isConj_arithFrobAt (𝓞 E) Gal(L/E) (contract j Q).asIdeal W.asIdeal
      ((contract_liesOver j Q hQ).over.symm.trans hW.over)
  rw [restrict j Q x ur,pair]

#print axioms under
#print axioms contract_liesOver
#print axioms local_restrict
#print axioms restrict
#print axioms abelian

end
end Proofs.Beal.VariableOrbitRankFrob
