module

public import Proofs.Beal.VariableOrbitGaussTraceSum
public import Proofs.Beal.VariableOrbitGaussSupport
public import Mathlib.NumberTheory.AddCharacter.Trace
import Mathlib.Tactic

/-! # Support of Gauss sums over finite extensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitGaussTraceSupport
open VariableOrbitGaussTraceSum
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {q : ℕ} [Fact q.Prime] {M : Type*} [Field M] [Finite M] [Algebra (ZMod q) M]
    {R : Type*} [CommRing R] {ξ : R}

theorem inverse (hξ : ξ^q=1) (h : (ξ^(q-1))^q = 1) :
    (ψ q M hξ)⁻¹ = ψ q M h := by
  ext x
  rw [AddChar.inv_apply,VariableOrbitGaussTraceSum.apply h]
  change AddChar.zmodChar q hξ (Algebra.trace (ZMod q) M (-x)) = _
  rw [map_neg,← AddChar.inv_apply]
  exact VariableOrbitGaussSupport.inverse hξ _

variable [IsDomain R] {c : Mˣ →* Rˣ}

theorem product (hξ : IsPrimitiveRoot ξ q) (nc : c ≠ 1) :
    G q (fun x => (c x:R)) ξ * G q (fun x => (↑((c x)⁻¹):R)) (ξ^(q-1)) =
      (Nat.card M:R) := by
  let _ := Fintype.ofFinite M
  have ne : MulChar.ofUnitHom c ≠ 1 := by
    intro e
    apply nc
    ext x
    rw [←MulChar.ofUnitHom_coe,e,MulChar.one_apply_coe]
    rfl
  have prim : (ψ q M hξ.pow_eq_one).IsPrimitive := by
    have eq : ψ q M hξ.pow_eq_one = AddChar.traceChar M hξ := by
      ext x
      rw [VariableOrbitGaussTraceSum.apply,AddChar.traceChar_apply]
    rw [eq]
    exact AddChar.isPrimitive_traceChar hξ
  have hi : (ξ^(q-1))^q = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
  have h := gaussSum_mul_gaussSum_eq_card ne prim
  rw [inverse hξ.pow_eq_one hi, ←gauss, ←gauss] at h
  simpa only [MulChar.ofUnitHom_coe,MulChar.inv_apply',←Units.val_inv_eq_inv_val,
    map_inv,Nat.card_eq_fintype_card] using h

theorem support (hξ : IsPrimitiveRoot ξ q) (nc : c ≠ 1) :
    G q (fun x => (c x:R)) ξ ∣ (Nat.card M:R) := ⟨_,(product hξ nc).symm⟩

#print axioms inverse
#print axioms product
#print axioms support
end
end Proofs.Beal.VariableOrbitGaussTraceSupport
