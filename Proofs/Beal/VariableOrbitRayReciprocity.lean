module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Frobenius

/-! # The principal ideal product for arithmetic Frobenius -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayReciprocity
open NumberField IsDedekindDomain
open scoped IsMulCommutative

/-- An injective finite list of primes contains the support of the principal
ideal. The primes above them may be chosen arbitrarily. -/
def Principal : Prop :=
  ∀ {E L : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
    {I : Type} [Fintype I] (v : I → HeightOneSpectrum (𝓞 E)) (w : I → HeightOneSpectrum (𝓞 L))
    (x : 𝓞 E), x ≠ 0 → (∀ P : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal) →
    Function.Injective v → (∀ i, (w i).asIdeal.LiesOver (v i).asIdeal) →
    (∀ P : HeightOneSpectrum (𝓞 E), x ∈ P.asIdeal → P ∈ Set.range v) →
    ∏ i, (arithFrobAt (S := 𝓞 L) (𝓞 E) Gal(L/E) (w i).asIdeal) ^
      multiplicity (v i).asIdeal (Ideal.span {x}) = 1

#print axioms Principal

end Proofs.Beal.VariableOrbitRayReciprocity
