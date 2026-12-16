module

public import Proofs.Beal.VariableOrbitCMPeriod
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic

/-! # The cyclotomic Frobenius coset including ramified primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMCyclotomic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
variable {N m p : ℕ} [NeZero N] [NeZero m] [hp : Fact p.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {N} ℚ E]
    (Q : Ideal (𝓞 E)) [Q.IsMaximal] [hov : Q.LiesOver (span {(p:ℤ)})]
local notation "γ" => galEquivZMod N E
attribute [local instance] Ideal.Quotient.field

omit hp in
include hov in
theorem reduction (dv : m ∣ N) (cop : p.Coprime m) (σ : Gal(E/ℚ)) (a : ℕ)
    (h : ∀ x : 𝓞 E, σ • x - x^a ∈ Q) :
    (ZMod.unitsMap dv (γ σ) : ZMod m) = a := by
  obtain ⟨t,ht⟩ := (show m ∣ N from dv)
  have ht0 : t ≠ 0 := by rintro rfl; simp [NeZero.ne N] at ht
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ E).toInteger_isPrimitiveRoot
  have hξ := hζ.pow_of_dvd ht0 (by rw [ht]; exact dvd_mul_left _ _)
  rw [show N / t = m by rw [ht,Nat.mul_div_cancel _ ht0.bot_lt]] at hξ
  have hred := hξ.idealQuotient_mk (I:=Q)
    (by simpa using IsMaximal.ne_top (inferInstance : Q.IsMaximal))
    (by rw [←Ideal.pow_inertiaDeg p Q]; exact cop.pow_left _)
  have eq := Ideal.Quotient.eq.mpr (h ((IsCyclotomicExtension.zeta_spec N ℚ E).toInteger ^ t))
  rw [galEquivZMod_smul_of_pow_eq N E σ ((hξ.pow_eq_one_iff_dvd _).mpr dv),
    map_pow,map_pow _ _ a,(hred.isOfFinOrder (NeZero.ne _)).pow_inj_mod,←hred.eq_orderOf,
    ←ZMod.natCast_eq_natCast_iff',ZMod.natCast_val] at eq
  exact eq

omit hp in
include hov in
theorem frobenius (dv : m ∣ N) (cop : p.Coprime m) :
    ∃ b : (ZMod N)ˣ, (ZMod.unitsMap dv b : ZMod m)=p ∧
      ∀ x : 𝓞 E, (γ).symm b • x - x^p ∈ Q := by
  let _ := IsCyclotomicExtension.isGalois {N} ℚ E
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(E/ℚ) Q
  have f (x : 𝓞 E) : σ • x - x^p ∈ Q := by
    have h : σ • x - x^Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
    rwa [←Ideal.over_def Q (span {(p : ℤ)}),Int.card_ideal_quot] at h
  exact ⟨γ σ,reduction E Q dv cop σ p f,by rwa [MulEquiv.symm_apply_apply]⟩

include hov in
theorem inertia (dv : m ∣ N) (split : N=m ∨ N=p*m) (cop : p.Coprime m) :
    (Q.inertia Gal(E/ℚ)).comap (γ).symm.toMonoidHom = (ZMod.unitsMap dv).ker := by
  let _ := IsCyclotomicExtension.isGalois {N} ℚ E
  apply Subgroup.eq_of_le_of_card_ge
  · intro u hu
    have h : (γ).symm u ∈ Q.inertia Gal(E/ℚ) := hu
    have eq := reduction E Q dv cop ((γ).symm u) 1
      (fun x => by rw [pow_one]; exact Ideal.mem_inertia.mp h x)
    rw [MulEquiv.apply_symm_apply,Nat.cast_one] at eq
    exact Units.ext eq
  have c₁ := Subgroup.card_ker_mul_card_of_surjective (ZMod.unitsMap_surjective dv)
  rw [Nat.card_eq_fintype_card (α:=(ZMod m)ˣ),ZMod.card_units_eq_totient,
      Nat.card_eq_fintype_card (α:=(ZMod N)ˣ),ZMod.card_units_eq_totient] at c₁
  have c₂ : Nat.card ((Q.inertia Gal(E/ℚ)).comap (γ).symm.toMonoidHom) =
      (span {(p:ℤ)}).ramificationIdxIn (𝓞 E) := by
    rw [← Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(E/ℚ)) _ Q]
    rw [Subgroup.comap_equiv_eq_map_symm']
    exact Nat.card_congr ((Q.inertia Gal(E/ℚ)).equivMapOfInjective (γ).toMonoidHom
      (γ).injective).toEquiv.symm
  rw [c₂]
  apply le_of_eq
  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (NeZero.pos m))
  rw [c₁]
  rcases split with h|h
  · rw [ramificationIdxIn_eq_of_not_dvd p E ((hp.out.coprime_iff_not_dvd).mp
        (show p.Coprime N by rwa [h])),one_mul,h]
  · rw [ramificationIdxIn_eq N (m:=m) (k:=0) E (by simpa using h)
        (hp.out.coprime_iff_not_dvd.mp cop),pow_zero,one_mul,h,
        Nat.totient_mul cop,Nat.totient_prime hp.out]

#print axioms frobenius
#print axioms inertia

end
end Proofs.Beal.VariableOrbitCMCyclotomic
