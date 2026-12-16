module

public import Proofs.Beal.VariableOrbitGaussCharacter
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! # Integral Jacobi character at a chosen residue root

The Gauss lift uses the inverse power character. Taking the inverse
residue basis while keeping the integral basis fixed gives the positive
power character needed for the small half of the Jacobi conjugates.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiCharacter
open NumberField VariableOrbitGaussCharacter
noncomputable section
set_option maxHeartbeats 600000

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hl : Fact ℓ.Prime]
    {K : Type*} [Field K] {z : K}

theorem divides {w : ZMod ℓ} (hw : IsPrimitiveRoot w p) : p ∣ ℓ-1 :=
  hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (hw.ne_zero hp.out.ne_zero))

def Fits (hz : IsPrimitiveRoot z p) (φ : 𝓞 K →+* ZMod ℓ)
    (χ : MulChar (ZMod ℓ) (𝓞 K)) : Prop :=
  ∀ x : (ZMod ℓ)ˣ, ∃ n : ℕ,
    χ x = hz.toInteger^n ∧ φ (χ x) = (x : ZMod ℓ)^((ℓ-1)/p)

theorem character (large : 2 < p) (hz : IsPrimitiveRoot z p)
    (φ : 𝓞 K →+* ZMod ℓ) (hφ : IsPrimitiveRoot (φ hz.toInteger) p) :
    ∃ χ : MulChar (ZMod ℓ) (𝓞 K), Fits hz φ χ ∧ χ ≠ 1 ∧ χ * χ ≠ 1 := by
  have dv := divides hφ
  obtain ⟨c,_,e⟩ := lift hz.toInteger_isPrimitiveRoot hφ.inv dv
  let χ := MulChar.ofUnitHom c
  have fit : Fits hz φ χ := by
    intro x
    obtain ⟨n,en,r⟩ := e x
    refine ⟨n,?_,?_⟩
    · exact (MulChar.ofUnitHom_coe c x).trans en
    change φ (MulChar.ofUnitHom c x) = _
    rw [MulChar.ofUnitHom_coe,en,map_pow]
    rw [inv_pow] at r
    exact inv_injective (eq_inv_of_mul_eq_one_left r)
  have ne : χ ≠ 1 := by
    intro eq
    obtain ⟨x,hx⟩ := witness dv
    obtain ⟨_,_,ex⟩ := fit x
    rw [eq,MulChar.one_apply_coe,map_one] at ex
    exact hx ex.symm
  have power : χ^p = 1 := by
    apply MulChar.ext
    intro x
    obtain ⟨n,en,_⟩ := fit x
    rw [MulChar.pow_apply_coe,en,pow_right_comm,hz.toInteger_isPrimitiveRoot.pow_eq_one,
      one_pow,MulChar.one_apply_coe]
  refine ⟨χ,fit,ne,?_⟩
  intro e2
  have h := orderOf_dvd_of_pow_eq_one (show χ^2 = 1 by rw [sq,e2])
  rw [orderOf_eq_prime power ne] at h
  exact Nat.not_le.mpr large (Nat.le_of_dvd (by decide) h)

#print axioms divides
#print axioms character

end
end Proofs.Beal.VariableOrbitJacobiCharacter
