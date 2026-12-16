module

public import Proofs.Beal.VariableOrbitRayOneDual
public import Proofs.Beal.VariableOrbitRayOnePrimes
public import Proofs.Beal.VariableOrbitRayTopTame
import Mathlib.Tactic

/-! # A tame-invariant character is detected on extended classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOneDescent
open NumberField IsDedekindDomain VariableClassAction
open VariableOrbitClassCount (prime)
noncomputable section
set_option maxHeartbeats 1300000

variable {B E : Type*} [Field B] [Field E] [NumberField B] [NumberField E]
    [Algebra B E] [IsGalois B E] {q : ℕ} [Fact q.Prime] {G : Type*} [CommGroup G]
    (χ : ClassGroup (𝓞 E) →* G)

/-- If the relative degree is prime to q, an invariant character of exponent
q that vanishes on extended ideal classes must vanish everywhere. -/
theorem detect (cop : q.Coprime (Module.finrank B E))
    (exponent : ∀ C, χ C ^ q = 1)
    (fixed : ∀ (σ : Gal(E/B)) C, χ (action E σ.toRingEquiv C) = χ C)
    (trivial : ∀ D, χ (ClassGroup.extendedHom (𝓞 B) (𝓞 E) D) = 1)
    (C : ClassGroup (𝓞 E)) : χ C = 1 := by
  apply VariableOrbitClassGenerate.test (p := q) χ _ C
  intro Q _
  let P := HeightOneSpectrum.under (𝓞 B) Q
  have : Q.asIdeal.LiesOver P.asIdeal := ⟨rfl⟩
  obtain ⟨n,hn,eq⟩ := VariableOrbitRayOnePrimes.value P χ fixed Q
  rw [trivial] at eq
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,← cop]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (exponent _))
    ((orderOf_dvd_of_pow_eq_one eq.symm).trans hn)

/-- Invariance under a single tame generator suffices. -/
theorem invariant {g : ℕ} (deg : Module.finrank B E = q-1)
    {ξ : E} (hξ : IsPrimitiveRoot ξ q) (gen : IsPrimitiveRoot (g : ZMod q) (q-1))
    (τ : Gal(E/B)) (raised : τ ξ = ξ^g)
    (fix : ∀ C, χ (action E τ.toRingEquiv C) = χ C)
    (σ : Gal(E/B)) (C : ClassGroup (𝓞 E)) : χ (action E σ.toRingEquiv C) = χ C := by
  obtain ⟨n,rfl⟩ := VariableOrbitRayTopTame.generates deg hξ gen τ raised σ
  induction n with
  | zero =>
    rw [pow_zero]
    change χ (action E 1 C) = χ C
    rw [map_one]
    rfl
  | succ n ih =>
    rw [pow_succ']
    change χ (action E (τ.toRingEquiv * (τ^n).toRingEquiv) C) = χ C
    rw [map_mul,MulAut.mul_apply,fix,ih]

#print axioms detect
#print axioms invariant

end
end Proofs.Beal.VariableOrbitRayOneDescent
