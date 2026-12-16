module

public import Proofs.Beal.VariableOrbitGaussExpansion
public import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic

/-! # Prime support of the integral Gaussian resolvent

Identify the two sums over units with Mathlib's characters extended by zero
and apply the primitive Gauss product identity.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussSupport
open VariableOrbitGaussExpansion Finset
noncomputable section
set_option maxHeartbeats 550000

variable {R : Type*} [CommRing R] {q : ℕ} [hq : Fact q.Prime] {ξ : R}

theorem units (χ : MulChar (ZMod q) R) (ψ : AddChar (ZMod q) R) :
    gaussSum χ ψ = ∑ x : (ZMod q)ˣ, χ x * ψ x := by
  let f : (ZMod q)ˣ ↪ ZMod q := ⟨((↑) : (ZMod q)ˣ → ZMod q),Units.val_injective⟩
  rw [gaussSum,← sum_subset (subset_univ (univ.map f)) (by
    intro a _ ha
    have na : ¬ IsUnit a := by
      intro h
      exact ha (mem_map.mpr ⟨h.unit,mem_univ _,h.unit_spec⟩)
    rw [MulChar.map_nonunit _ na,zero_mul]),sum_map]
  rfl

theorem inverse (hξ : ξ^q=1) (x : ZMod q) :
    (AddChar.zmodChar q hξ)⁻¹ x=(ξ^(q-1))^x.val := by
  have h : -x = (((q-1)*x.val:ℕ):ZMod q) := by
    rw [Nat.cast_mul,Nat.cast_sub hq.out.one_lt.le,Nat.cast_one,ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring
  rw [AddChar.inv_apply,h,AddChar.zmodChar_apply',pow_mul]

variable [IsDomain R] {c : (ZMod q)ˣ →* Rˣ}

theorem product (hξ : IsPrimitiveRoot ξ q) (nc : c ≠ 1) :
    G q (fun x => (c x:R)) ξ * G q (fun x => (↑((c x)⁻¹):R)) (ξ^(q-1)) = (q:R) := by
  have ne : MulChar.ofUnitHom c ≠ 1 := by
    intro e
    apply nc
    ext x
    rw [←MulChar.ofUnitHom_coe,e,MulChar.one_apply_coe]
    rfl
  have h := gaussSum_mul_gaussSum_eq_card ne (AddChar.zmodChar_primitive_of_primitive_root q hξ)
  rw [units,units,ZMod.card] at h
  simpa only [G,MulChar.ofUnitHom_coe,AddChar.zmodChar_apply,MulChar.inv_apply',
    ←Units.val_inv_eq_inv_val,map_inv,inverse] using h

theorem support (hξ : IsPrimitiveRoot ξ q) (nc : c ≠ 1) :
    G q (fun x => (c x:R)) ξ ∣ (q:R) := ⟨_,(product hξ nc).symm⟩

#print axioms product
#print axioms support
end
end Proofs.Beal.VariableOrbitGaussSupport
