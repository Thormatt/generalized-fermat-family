module

public import Proofs.Beal.VariableOrbitRayReciprocity
import Mathlib.Tactic

/-! # Detection by a finite Frobenius in a totally complex unramified extension -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinDetect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain
open scoped IsMulCommutative

/-- Even an arbitrary choice of a prime above each base prime suffices. -/
def Detect : Prop :=
  ∀ {E L : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
    (w : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 L)),
    (∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal) →
    (∀ P, (w P).asIdeal.LiesOver P.asIdeal) →
    (∀ P, arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E) (w P).asIdeal = 1) →
    ∀ τ : Gal(L/E), τ=1

#print axioms Detect

end
end Proofs.Beal.VariableOrbitArtinDetect
