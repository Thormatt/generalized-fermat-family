module

public import Proofs.Beal.VariableOrbitArtinTransport
public import Proofs.Beal.VariableOrbitRayOneExtend
public import Proofs.Beal.VariableOrbitClassGenerate
import Mathlib.Tactic

/-! # Inducing the Kummer action on the entire Frobenius character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinAction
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

open VariableClassAction (action)
open VariableOrbitArtinTransport (moved unique)
open VariableOrbitClassCount (prime)
variable (χ : ClassGroup (𝓞 E) →* Gal(L/E))
    (unram : ∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal)
    (eval : ∀ (P : HeightOneSpectrum (𝓞 E)) (Q : HeightOneSpectrum (𝓞 L)),
      Q.asIdeal.LiesOver P.asIdeal → χ (ClassGroup.mk0 (prime P)) =
        arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) Q.asIdeal)
include compat unram eval

theorem equivariant (ψ : Gal(L/E) →* Gal(L/E)) (cross : ∀ (τ : Gal(L/E)) x, ρ (τ x) = ψ τ (ρ x))
    (C : Cl) : χ (action E σ C)=ψ (χ C) := by
  let φ : Cl →* Gal(L/E) := (χ.comp (action E σ).toMonoidHom)/(ψ.comp χ)
  apply div_eq_one.mp
  change φ C=1
  apply VariableOrbitClassGenerate.test (p:=2) φ _ C
  intro P _
  have arithmetic (W : PL) : IsArithFrobAt (𝓞 E) (fr W.asIdeal) W.asIdeal :=
    IsArithFrobAt.arithFrobAt (𝓞 E) Gal(L/E) W.asIdeal
  obtain ⟨⟨J,hJ,overJ⟩⟩ := P.asIdeal.nonempty_primesOver (S:=𝓞 L)
  let Q : PL := ⟨J,hJ,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot J⟩
  have lies : Q.asIdeal.LiesOver P.asIdeal := overJ
  change χ (action E σ (ClassGroup.mk0 (prime P))) / ψ (χ (ClassGroup.mk0 (prime P))) = 1
  rw [div_eq_one,VariableOrbitRayOneExtend.prime_eq σ P (move σ P) rfl,
    eval _ _ (liesOver σ ρ compat lies),eval P Q lies]
  exact unique _ (unram _) _ (moved σ ρ compat lies
    (arithmetic Q) _ (cross _))

#print axioms equivariant

end
end Proofs.Beal.VariableOrbitArtinAction
