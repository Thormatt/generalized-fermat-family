module

public import Proofs.Beal.VariableOrbitClassCount
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic

/-! # Extending prime values to an ideal class character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinProduct
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableOrbitClassCount
open scoped nonZeroDivisors Classical
variable {K : Type} [Field K] [NumberField K]
local notation "OK" => 𝓞 K
local notation "I₀" => (Ideal OK)⁰
local notation "X" => HeightOneSpectrum OK
local notation "Cl" => ClassGroup OK
variable {G : Type*} [CommGroup G] (f : HeightOneSpectrum (𝓞 K) → G)

theorem mult_finite (I : I₀) (P : X) : FiniteMultiplicity P.asIdeal I.val :=
  Ideal.finiteMultiplicity P.isPrime.ne_top (nonZeroDivisors.coe_ne_zero I)

theorem support (I : I₀) :
    Function.mulSupport (fun P : X => f P ^ multiplicity P.asIdeal I.val) ⊆
    {P : X | P.asIdeal ∣ I.val} := by
  intro P h
  by_contra n
  exact h (by dsimp only; rw [(multiplicity_eq_zero (mult_finite I P)).mpr n,pow_zero])

theorem finite (I : I₀) :
    Function.HasFiniteMulSupport (fun P : X => f P ^ multiplicity P.asIdeal I.val) :=
  (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).subset (support f I)

def ideals : I₀ →* G where
  toFun I := ∏ᶠ P : X, f P ^ multiplicity P.asIdeal I.val
  map_one' := by
    apply finprod_eq_one_of_forall_eq_one
    intro P
    rw [(multiplicity_eq_zero (mult_finite 1 P)).mpr (mt isUnit_of_dvd_one P.prime.not_isUnit),pow_zero]
  map_mul' I J := by
    refine Eq.trans (finprod_congr ?_) (finprod_mul_distrib (finite f I) (finite f J))
    intro P
    rw [show multiplicity P.asIdeal (I*J).val = _ from
      multiplicity_mul P.prime (a:=I.val) (b:=J.val) (mult_finite (I*J) P),pow_add]

theorem at_prime (P : X) : ideals f (prime P)=f P := by
  change (∏ᶠ Q : X, f Q ^ multiplicity Q.asIdeal P.asIdeal)=f P
  rw [finprod_eq_single _ P, multiplicity_self (mult_finite (prime P) P),pow_one]
  intro Q ne
  have nd : ¬Q.asIdeal ∣ P.asIdeal := by
    intro div
    exact ne (HeightOneSpectrum.asIdeal_injective
      (P.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.dvd_iff_le.mp div)).symm)
  rw [(multiplicity_eq_zero (Ideal.finiteMultiplicity Q.isPrime.ne_top P.ne_bot)).mpr nd,pow_zero]

theorem descend (principal : ∀ I : I₀, ∀ x : OK, x≠0 → I.val=Ideal.span {x} → ideals f I=1) :
    ∃ χ : Cl →* G, ∀ P : X, χ (ClassGroup.mk0 (prime P)) = f P := by
  have eq {I J : I₀} (same : ClassGroup.mk0 I=ClassGroup.mk0 J) : ideals f I=ideals f J := by
    obtain ⟨x,y,nx,ny,h⟩ := ClassGroup.mk0_eq_mk0_iff.mp same
    let A : I₀ := ⟨Ideal.span {x},mem_nonZeroDivisors_of_ne_zero
      (mt Ideal.span_singleton_eq_bot.mp nx)⟩
    let B : I₀ := ⟨Ideal.span {y},mem_nonZeroDivisors_of_ne_zero
      (mt Ideal.span_singleton_eq_bot.mp ny)⟩
    have e := congrArg (ideals f) (show A*I=B*J from Subtype.ext h)
    rwa [map_mul,map_mul,principal A x nx rfl,principal B y ny rfl,one_mul,one_mul] at e
  choose rep hrep using (ClassGroup.mk0_surjective (R := 𝓞 K))
  let χ : Cl →* G :=
    { toFun := fun C => ideals f (rep C)
      map_one' := (eq ((hrep 1).trans (map_one ClassGroup.mk0).symm)).trans (map_one _)
      map_mul' := fun C D => (eq (show ClassGroup.mk0 (rep (C*D)) =
        ClassGroup.mk0 (rep C * rep D) by rw [map_mul,hrep,hrep,hrep])).trans (map_mul _ _ _) }
  exact ⟨χ,fun P => (eq (hrep _)).trans (at_prime f P)⟩

#print axioms ideals
#print axioms at_prime
#print axioms descend

end
end Proofs.Beal.VariableOrbitArtinProduct
