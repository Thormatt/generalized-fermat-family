module

public import Proofs.Beal.VariableOrbitArtinProduct
public import Proofs.Beal.VariableOrbitArtinDetect
import Mathlib.Tactic

/-! # A nontrivial ideal class character prescribed by arithmetic Frobenius -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinClass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableOrbitClassCount
open scoped IsMulCommutative nonZeroDivisors Classical
variable {E L : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field L] [NumberField L] [Algebra E L] [FiniteDimensional E L] [IsAbelianGalois E L]
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "PL" => HeightOneSpectrum (𝓞 L)
local notation "Cl" => ClassGroup (𝓞 E)
local notation "fr" => arithFrobAt (S:=𝓞 L) (𝓞 E) Gal(L/E)

open VariableOrbitArtinProduct (support descend)
open VariableOrbitRayReciprocity (Principal)
open VariableOrbitArtinDetect (Detect)

theorem character (recip : Principal) (detect : Detect)
    (unram : ∀ P : PL, Algebra.IsUnramifiedAt (𝓞 E) P.asIdeal)
    {τ : Gal(L/E)} (nontriv : τ≠1) :
    ∃ χ : Cl →* Gal(L/E), (∃ C, χ C ≠ 1) ∧
      ∀ (P : PE) (Q : PL), Q.asIdeal.LiesOver P.asIdeal → χ (ClassGroup.mk0 (prime P)) = fr Q.asIdeal := by
  have lift (P : PE) : ∃ Q : PL, Q.asIdeal.LiesOver P.asIdeal := by
    obtain ⟨⟨Q,hQ,hOver⟩⟩ := P.asIdeal.nonempty_primesOver (S:=𝓞 L)
    exact ⟨⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩,hOver⟩
  choose w hw using lift
  let f (P : PE) := fr (w P).asIdeal
  have principal (I : (Ideal (𝓞 E))⁰) (x : 𝓞 E) (nx : x≠0) (e : I.val=Ideal.span {x}) :
      VariableOrbitArtinProduct.ideals f I=1 := by
    let S := {P : PE | P.asIdeal ∣ I.val}
    have fin : S.Finite := Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)
    let _ := fin.fintype
    have prod := recip (fun P : S => P.val) (fun P : S => w P.val) x nx unram
      Subtype.val_injective (fun P => hw P.val) (by
        intro P mem
        exact ⟨⟨P,by change P.asIdeal ∣ I.val; rw [e,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]; exact mem⟩,rfl⟩)
    change (∏ᶠ P : PE, f P ^ multiplicity P.asIdeal I.val)=1
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=fin.toFinset)
      (fun P hP => fin.mem_toFinset.mpr (support f I hP))]
    rw [Finset.prod_subtype fin.toFinset (fun P => fin.mem_toFinset),e]
    exact prod
  obtain ⟨χ,hχ⟩ := descend f principal
  refine ⟨χ,?_,?_⟩
  · by_contra! trivial
    apply nontriv
    exact detect w unram hw (fun P => (hχ P).symm.trans (trivial _)) τ
  intro P Q lies
  rw [hχ]
  apply isConj_iff_eq.mp
  exact isConj_arithFrobAt (𝓞 E) Gal(L/E) (w P).asIdeal Q.asIdeal
    ((hw P).over.symm.trans lies.over)

#print axioms character

end
end Proofs.Beal.VariableOrbitArtinClass
