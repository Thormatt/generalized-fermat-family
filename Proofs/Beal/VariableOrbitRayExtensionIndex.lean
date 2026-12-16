module

public import Proofs.Beal.VariableOrbitRayRamification
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Tactic

/-! # Unramifiedness over arbitrary finite Witt coefficient fields -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayExtensionIndex
open NumberField IsDedekindDomain VariableAmbient VariableWitt VariableIntegral
open VariableOrbitRayResidue
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [hq : Fact q.Prime]
    {K : Type*} [Field K] [Finite K] [CharP K q]
    {M : Type*} [Field M] [Finite M] [CharP M q]
    {E L : Type*} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (g : E →+* T q K) (f : L →+* T q M) (i : K →+* M)
    (sq : ∀ y, f (algebraMap E L y) = VariableOrbitWittInclude.ext q i (g y))

include sq in
theorem over_prime : (prime f).asIdeal.LiesOver (prime g).asIdeal := by
  constructor
  apply Ideal.ext
  intro x
  change red g x = 0 ↔ red f (algebraMap (𝓞 E) (𝓞 L) x) = 0
  have eq : red f (algebraMap (𝓞 E) (𝓞 L) x) = i (red g x) :=
    VariableOrbitRayCard.natural i (a:=integer g x)
      (b:=integer f (algebraMap (𝓞 E) (𝓞 L) x)) (sq (x:E))
  rw [eq,map_eq_zero_iff _ i.injective]

variable {x : 𝓞 E} (hx : g (x:E) = ξ q K)

open VariableOrbitRayRamification (first)

include sq hx in
theorem index : (prime f).asIdeal.ramificationIdx (𝓞 E) = 1 := by
  let _ := over_prime g f i sq
  have hz : f (algebraMap (𝓞 E) (𝓞 L) x : L) = ξ q M := by
    change f (algebraMap E L (x:E)) = _
    rw [sq,hx,VariableOrbitWittInclude.root]
  have e := HeightOneSpectrum.intValuation_liesOver (prime g) (prime f) (x-1)
  rw [map_sub (algebraMap (𝓞 E) (𝓞 L)),map_one (algebraMap (𝓞 E) (𝓞 L)),
    first g x hx,first f _ hz,←WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul,mul_neg_one] at e
  omega

include sq hx in
theorem inertia [IsGalois E L] :
    (prime f).asIdeal.inertia Gal(L/E) = ⊥ := by
  let _ := over_prime g f i sq
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  apply (Subgroup.eq_bot_iff_card _).mpr
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(L/E)) (prime g).asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx (prime g).asIdeal (prime f).asIdeal Gal(L/E)]
  exact index g f i sq hx

variable [IsGalois E L]

include sq hx in
theorem above (P : HeightOneSpectrum (𝓞 L)) (hP : P.asIdeal.LiesOver (prime g).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal := by
  let _ := over_prime g f i sq
  let _ : IsGaloisGroup Gal(L/E) (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ E L
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup (prime g).asIdeal P.asIdeal
    (prime f).asIdeal Gal(L/E)]
  exact index g f i sq hx

section Family
variable {I : Type*} (G : I → E →+* T q K)
    (F : I → L →+* T q M)
    (compat : ∀ d u, F d (algebraMap E L u) = VariableOrbitWittInclude.ext q i (G d u))
    (root : ∀ d, G d (x:E) = ξ q K)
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

#print axioms over_prime
#print axioms index
#print axioms inertia
#print axioms above
#print axioms everywhere

end
end Proofs.Beal.VariableOrbitRayExtensionIndex
