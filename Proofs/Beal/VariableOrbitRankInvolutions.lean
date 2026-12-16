module

public import Proofs.Beal.VariableOrbitRayEvenUnit
public import Proofs.Beal.VariableClassAction
import Mathlib.Tactic

/-! # The two commuting involutions at conductor pq

The first inverts the pth roots. Its product with complex conjugation
inverts just the qth roots. The same identities hold on power classes
and on the ordinary ideal class group.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInvolutions
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

open NumberField VariableCover VariableLocalization VariableAwayFields
open VariableClassAction (action)
open IsCyclotomicExtension.Rat

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
local notation "θ" => j E h

def conjugation : E ≃+* E :=
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  (IsCMField.complexConj E).toRingEquiv

def τ : E ≃+* E := θ * conjugation E h

theorem θ_xi : θ (xi E h) = xi E h := j_xi E h (xi_primitive E h).pow_eq_one

omit hp in
theorem conjugate {x : E} {n : ℕ} [NeZero n] (hx : x^n = 1) :
    conjugation E h x = x⁻¹ := by
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  change IsCMField.complexConj E x = _
  apply φ.injective
  rw [map_inv₀,IsCMField.complexEmbedding_complexConj]
  apply (Complex.inv_eq_conj _).symm
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [←map_pow,hx,map_one]) (NeZero.ne n)

theorem τ_xi : τ E h (xi E h) = (xi E h)⁻¹ := by
  change θ (conjugation E h (xi E h)) = _
  rw [conjugate E h (xi_primitive E h).pow_eq_one,map_inv₀,θ_xi]

theorem τ_z : τ E h (z E h) = z E h := by
  change θ (conjugation E h (z E h)) = _
  rw [conjugate E h (z_primitive E h).pow_eq_one,map_inv₀,
    j_z E h (z_primitive E h).pow_eq_one,inv_inv]

theorem square : θ * θ = 1 := by
  have eq := pow_orderOf_eq_one (sigma E h)
  rw [order_sigma,sq] at eq
  exact RingEquiv.ext fun x => DFunLike.congr_fun eq x

theorem rev : θ * τ E h = conjugation E h := by rw [τ,←mul_assoc,square,one_mul]

theorem commute : θ * τ E h = τ E h * θ := by
  have c : sigma E h * (τ E h).toRatAlgEquiv = (τ E h).toRatAlgEquiv * sigma E h := by
    apply (galEquivZMod (p*q) E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact RingEquiv.ext fun x => DFunLike.congr_fun c x

theorem tame_square : τ E h * τ E h = 1 := by
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have cc : conjugation E h * conjugation E h = 1 :=
    RingEquiv.ext fun x => IsCMField.complexConj_apply_apply E x
  calc
    _ = θ * τ E h * (θ * τ E h) := by
      rw [←mul_assoc, mul_assoc (j E h) (τ E h),←commute,←mul_assoc,square,one_mul]
    _ = 1 := by rw [rev,cc]

theorem field : Function.Involutive θ ∧ Function.Involutive (τ E h) ∧
    Function.Commute θ (τ E h) :=
  ⟨fun x => DFunLike.congr_fun (square E h) x,fun x => DFunLike.congr_fun (tame_square E h) x,
    fun x => DFunLike.congr_fun (commute E h) x⟩

theorem power_conjugation (c : PowerClasses q E) :
    powerMap q (conjugation E h).toRingHom c =
      powerMap q (θ).toRingHom (powerMap q (τ E h).toRingHom c) := by
  rw [←rev]
  obtain ⟨_,rfl⟩ := QuotientGroup.mk'_surjective (VariableCover.powers q E) c
  rfl

theorem powers :
    Function.Involutive (powerMap q (θ).toRingHom) ∧
    Function.Involutive (powerMap q (τ E h).toRingHom) ∧
    Function.Commute (powerMap q (θ).toRingHom) (powerMap q (τ E h).toRingHom) := by
  have mul (a b : E ≃+* E) (c : PowerClasses q E) :
      powerMap q a.toRingHom (powerMap q b.toRingHom c) = powerMap q (a*b).toRingHom c := by
    obtain ⟨_,rfl⟩ := QuotientGroup.mk'_surjective (VariableCover.powers q E) c
    rfl
  have id (c : PowerClasses q E) : powerMap q (1 : E ≃+* E).toRingHom c = c := by
    obtain ⟨_,rfl⟩ := QuotientGroup.mk'_surjective (VariableCover.powers q E) c
    rfl
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [mul,square,id]
  · rw [mul,tame_square,id]
  · rw [mul,mul,commute]

theorem classes :
    Function.Involutive (action E (θ)) ∧ Function.Involutive (action E (τ E h)) ∧
    Function.Commute (action E (θ)) (action E (τ E h)) := by
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact DFunLike.congr_fun
      ((map_mul (action E) θ θ).symm.trans ((congrArg (action E) (square E h)).trans
        (map_one (action E)))) x
  · exact DFunLike.congr_fun
      ((map_mul (action E) (τ E h) (τ E h)).symm.trans ((congrArg (action E) (tame_square E h)).trans
        (map_one (action E)))) x
  · exact DFunLike.congr_fun
      ((map_mul (action E) θ (τ E h)).symm.trans ((congrArg (action E) (commute E h)).trans
        (map_mul (action E) (τ E h) θ))) x

#print axioms θ_xi
#print axioms τ_xi
#print axioms τ_z
#print axioms field
#print axioms power_conjugation
#print axioms powers
#print axioms classes

end
end Proofs.Beal.VariableOrbitRankInvolutions
