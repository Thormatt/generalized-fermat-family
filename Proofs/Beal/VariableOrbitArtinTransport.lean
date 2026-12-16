module

public import Proofs.Beal.VariableOrbitArtinPrimes
import Mathlib.Tactic

/-! # Transport of arithmetic Frobenius between moved primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinTransport
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableOrbitClassCount
open scoped IsMulCommutative nonZeroDivisors Classical
variable {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "PL" => HeightOneSpectrum (𝓞 L)
local notation "Cl" => ClassGroup (𝓞 E)
local notation "fr" => arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E)
open VariableOrbitArtinPrimes (move liesOver mem size)
variable (σ : E ≃+* E) (ρ : L ≃+* L)
    (compat : ∀ x, ρ (algebraMap E L x)=algebraMap E L (σ x))

theorem unique (Q : PL) (unram : Algebra.IsUnramifiedAt (𝓞 E) Q.asIdeal)
    (τ : Gal(L/E)) (hτ : IsArithFrobAt (𝓞 E) τ Q.asIdeal) : fr Q.asIdeal=τ := by
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  let _ : FaithfulSMul Gal(L/E) (𝓞 L) := IsGaloisGroup.faithful (𝓞 E)
  have eq := (IsArithFrobAt.arithFrobAt (𝓞 E) Gal(L/E) Q.asIdeal).eq_of_isUnramifiedAt
    hτ Q.asIdeal.primeCompl_le_nonZeroDivisors
  exact eq_of_smul_eq_smul fun x : 𝓞 L => DFunLike.congr_fun eq x

omit [FiniteDimensional E L] in
include compat in
theorem moved {P : PE} {Q : PL} (lies : Q.asIdeal.LiesOver P.asIdeal)
    {τ : Gal(L/E)} (hτ : IsArithFrobAt (𝓞 E) τ Q.asIdeal)
    (ψ : Gal(L/E)) (cross : ∀ x, ρ (τ x) = ψ (ρ x)) :
    IsArithFrobAt (𝓞 E) ψ (move ρ Q).asIdeal := by
  let r := RingOfIntegers.mapRingEquiv ρ
  have h := liesOver σ ρ compat lies
  intro x
  obtain ⟨y,rfl⟩ := r.surjective x
  have eq : ψ • (r y)=r (τ • y) := RingOfIntegers.ext (cross y).symm
  change ψ • (r y) - (r y)^Nat.card (𝓞 E ⧸ (move ρ Q).asIdeal.under (𝓞 E)) ∈ _
  rw [eq,←h.over,size,←map_pow,←map_sub]
  apply (mem ρ Q _).mpr
  rw [lies.over]
  exact hτ y

#print axioms unique
#print axioms moved

end
end Proofs.Beal.VariableOrbitArtinTransport
