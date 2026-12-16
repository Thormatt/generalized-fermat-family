module

public import Proofs.Beal.VariableOrbitRayFrobenius
import Mathlib.Tactic

/-! # Every prime over a split Witt place is unramified -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayUnramified
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (g : E →+* T q (ZMod q)) (f : L →+* T q M) (i : ZMod q →+* M)
    (sq : ∀ y, f (algebraMap E L y) = VariableOrbitWittInclude.ext q i (g y))
    {x : 𝓞 E} (hx : g (x:E) = ξ q (ZMod q)) [IsGalois E L]

include sq hx in
theorem above (P : HeightOneSpectrum (𝓞 L)) (hP : P.asIdeal.LiesOver (prime g).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  let _ := VariableOrbitRayCard.over_prime g f i sq
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup (prime g).asIdeal P.asIdeal
    (prime f).asIdeal Gal(L/E)]
  exact VariableOrbitRayRamification.index g f i sq hx

section Family
variable {I : Type*} (G : I → E →+* T q (ZMod q))
    (F : I → L →+* T q M)
    (compat : ∀ d u, F d (algebraMap E L u) = VariableOrbitWittInclude.ext q i (G d u))
    (root : ∀ d, G d (x:E) = ξ q (ZMod q))
    (cover : ∀ p : HeightOneSpectrum (𝓞 E), (q:𝓞 E) ∈ p.asIdeal →
      p ∈ Set.range (fun d => prime (G d)))
include compat root cover

theorem at_exponent (P : HeightOneSpectrum (𝓞 L)) (hp : (q:𝓞 L) ∈ P.asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  have hlie : P.asIdeal.LiesOver (P.under (𝓞 E)).asIdeal :=
    Ideal.over_under (A:=𝓞 E) P.asIdeal
  have mem : (q:𝓞 E) ∈ (P.under (𝓞 E)).asIdeal := by
    rw [Ideal.mem_of_liesOver P.asIdeal (P.under (𝓞 E)).asIdeal,map_natCast]
    exact hp
  obtain ⟨d,hd⟩ := cover (P.under (𝓞 E)) mem
  change prime (G d) = P.under (𝓞 E) at hd
  exact above (G d) (F d) i (compat d) (root d) P (by rw [hd]; exact hlie)

theorem everywhere (away : ∀ P : HeightOneSpectrum (𝓞 L), (q:𝓞 L) ∉ P.asIdeal →
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal) (P : HeightOneSpectrum (𝓞 L)) :
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  by_cases h : (q:𝓞 L) ∈ P.asIdeal
  · exact at_exponent i G F compat root cover P h
  · exact away P h

end Family

#print axioms above
#print axioms at_exponent
#print axioms everywhere

end
end Proofs.Beal.VariableOrbitRayUnramified
