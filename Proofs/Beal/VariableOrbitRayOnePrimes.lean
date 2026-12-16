module

public import Proofs.Beal.VariableOrbitRayOneExtend
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic

/-! # Evaluation of a Galois-invariant character on an extended prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOnePrimes
open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitClassCount (prime)
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1800000

variable {B E : Type*} [Field B] [Field E] [NumberField B] [NumberField E] [Algebra B E]
    (P : HeightOneSpectrum (𝓞 B))
local notation "U" => P.asIdeal.primesOver (𝓞 E)

def lift (a : U) : HeightOneSpectrum (𝓞 E) :=
  ⟨a.1,a.2.1,Ideal.ne_bot_of_mem_primesOver P.ne_bot a.2⟩

theorem product :
    ClassGroup.extendedIdeal (𝓞 B) (𝓞 E) (prime P) =
      ∏ a : U, (prime (lift P a))^a.val.ramificationIdx (𝓞 B) := by
  apply Subtype.ext
  rw [Submonoid.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow,prime,lift]
  rw [Ideal.map_algebraMap_eq_finsetProd_pow P.ne_bot]
  exact (Finset.prod_set_coe (f := fun a : Ideal (𝓞 E) => a^a.ramificationIdx (𝓞 B)) U).symm

variable [IsGalois B E]

/-- In a Galois extension this exponent divides the degree, with quotient
the common residue degree above P. -/
theorem divides : (∑ a : U, a.val.ramificationIdx (𝓞 B)) ∣ Module.finrank B E := by
  have : IsGaloisGroup Gal(E/B) (𝓞 B) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ B E
  have eq := Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 E)
  rw [← IsFractionRing.finrank_eq (𝓞 B) B (𝓞 E) E] at eq
  refine ⟨P.asIdeal.inertiaDegIn (𝓞 E), ?_⟩
  rw [←eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have : a.val.IsPrime := a.2.1
  have : a.val.LiesOver P.asIdeal := a.2.2
  rw [Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal a.val Gal(E/B)]

variable {G : Type*} [CommGroup G] (χ : ClassGroup (𝓞 E) →* G)
    (fixed : ∀ (σ : Gal(E/B)) C, χ (action E σ.toRingEquiv C) = χ C)
    (Q : HeightOneSpectrum (𝓞 E)) [Q.asIdeal.LiesOver P.asIdeal]

include fixed in
theorem same (a : U) : χ (ClassGroup.mk0 (prime (lift P a))) = χ (ClassGroup.mk0 (prime Q)) := by
  have : IsGaloisGroup Gal(E/B) (𝓞 B) (𝓞 E) :=
    IsGaloisGroup.of_isFractionRing _ _ _ B E
  have : a.val.IsPrime := a.2.1
  have : a.val.LiesOver P.asIdeal := a.2.2
  obtain ⟨σ,mov⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P.asIdeal Q.asIdeal a.val Gal(E/B)
  rw [← VariableOrbitRayOneExtend.prime_eq σ.toRingEquiv Q (lift P a) mov, fixed]

include fixed in
/-- The exponent contributed by a whole fibre is the sum of the
ramification indices. It divides the relative degree. -/
theorem value : ∃ n : ℕ, n ∣ Module.finrank B E ∧
    χ (ClassGroup.extendedHom (𝓞 B) (𝓞 E) (ClassGroup.mk0 (prime P))) =
      χ (ClassGroup.mk0 (prime Q))^n := by
  refine ⟨_,divides (E:=E) P,?_⟩
  rw [ClassGroup.extendedHom_mk0,product,map_prod,map_prod,← Finset.prod_pow_eq_pow_sum]
  simp only [map_pow,same P χ fixed Q]

#print axioms value

end
end Proofs.Beal.VariableOrbitRayOnePrimes
