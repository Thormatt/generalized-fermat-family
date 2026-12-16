module

public import Proofs.Beal.VariableOrbitJacobiResidue
import Mathlib.Tactic

/-! # Every prime in the root ideal of the signed quotient is split -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiPlaces
open NumberField FractionalIdeal IsDedekindDomain
open VariableQuotient (FI)
open VariableOrbitRayQuotientAction (X)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
    {p q : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {z : K} {a b c : ℤ}

theorem split_of_coprime (hq : q≠0) (hz : IsPrimitiveRoot z p) (hab : IsCoprime a b)
    {I : (FI K)ˣ} (root : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z))
    (P : HeightOneSpectrum (𝓞 K)) (support : count K P (I:FI K)≠0) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (φ : 𝓞 K →+* ZMod l),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) p := by
  obtain ⟨away,hit⟩ := VariableOrbitJacobiSupport.support hq hz root P support
  obtain ⟨l,hl,u,ι,hu,e⟩ := VariableOrbitJacobiSplit.root hz hab P away hit
  obtain ⟨φ,hφ⟩ := VariableOrbitJacobiResidue.evaluate hz hu
  exact ⟨l,hl,φ,VariableOrbitJacobiResidue.kernel hz P ι e φ hφ,by rwa [hφ]⟩

theorem split (hpo : Odd p) (hq : q≠0) (hz : IsPrimitiveRoot z p)
    (hg : Int.gcd (Int.gcd a b) c=1) (he : a^p+b^p=c^q) (_hc : c≠0)
    {I : (FI K)ˣ} (root : (I:FI K)^q=spanSingleton (𝓞 K)⁰ (X a b z))
    (P : HeightOneSpectrum (𝓞 K)) (support : count K P (I:FI K)≠0) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (φ : 𝓞 K →+* ZMod l),
      (∀ x, x ∈ P.asIdeal ↔ φ x=0) ∧ IsPrimitiveRoot (φ hz.toInteger) p :=
  split_of_coprime hq hz (VariableQuotient.coprime_inputs hpo.pos.ne' hg he) root P support

#print axioms split_of_coprime
#print axioms split
end
end Proofs.Beal.VariableOrbitJacobiPlaces
