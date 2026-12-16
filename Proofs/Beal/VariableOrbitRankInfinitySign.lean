module

public import Proofs.Beal.VariableOrbitRankInfinityChoice
import Mathlib.Tactic

/-! # Conjugation on the infinity parameters and tangent

The common curve parameters and the reference are invariant. The paired
tangent changes sign for any ordered triple of inverted labels.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinitySign
noncomputable section
set_option maxHeartbeats 1500000

open VariableOrbitRankProduct (δ r R invert)
open VariableOrbitRankCross (cross)
open VariableOrbitRankInfinityDistinct (J L C)
open VariableOrbitRankInfinityPoint (scale beta ref)
variable {K H : Type*} [Field K] [Field H]

theorem delta_inv (x : K) : δ x⁻¹ = δ x := by
  rw [δ,δ,inv_inv,mul_comm]

theorem C_inv (o : Bool) (z : K) : C o z⁻¹ = C o z := by
  cases o <;> simp only [C,J,L,Bool.false_eq_true,↓reduceIte,inv_pow,delta_inv]

section Maps

variable {T : Type*} [FunLike T K H] [RingHomClass T K H] (σ : T)

theorem map_delta (x : K) : σ (δ x) = δ (σ x) := by
  rw [δ,δ,map_mul,map_sub,map_sub,map_one,map_inv₀]

theorem map_C (o : Bool) (z : K) : σ (C o z) = C o (σ z) := by
  cases o <;> simp only [C,J,L,Bool.false_eq_true,↓reduceIte,cross,map_div₀,map_mul,map_sub,
    map_delta,map_pow]

theorem map_scale (c : K) : σ (scale c) = scale (σ c) := by
  simp only [scale,map_div₀,map_neg,map_pow,map_sub,map_mul,map_one,map_ofNat]

theorem map_beta (g : ℕ) (c : K) : σ (beta g c) = beta g (σ c) := by
  simp only [beta,map_div₀,map_pow,map_scale,map_mul,map_ofNat,map_sub,map_one]

theorem map_ref (g : ℕ) (c : K) : σ (ref g c) = ref g (σ c) := by
  simp only [ref,map_div₀,map_pow,map_scale,map_ofNat]

theorem map_R (x y : K) : σ (R x y) = R (σ x) (σ y) := by
  simp only [R,r,map_add,map_div₀,map_mul,map_one,map_sub]

end Maps

section Sign

variable {T : Type*} [FunLike T K K] [RingHomClass T K K] {σ : T} {z x y j k : K}

theorem fixed_delta (hz : σ z = z⁻¹) : σ (δ z) = δ z := by
  rw [map_delta,hz,delta_inv]

theorem fixed_C (hz : σ z = z⁻¹) (o : Bool) : σ (C o z) = C o z := by
  rw [map_C,hz,C_inv]

theorem fixed (hz : σ z = z⁻¹) (o : Bool) (g : ℕ) :
    σ (scale (C o z)) = scale (C o z) ∧
    σ (beta g (C o z)) = beta g (C o z) ∧
    σ (ref g (C o z)) = ref g (C o z) := by
  rw [map_scale,map_beta,map_ref,fixed_C hz]
  exact ⟨rfl,rfl,rfl⟩

theorem negative (nx : x ≠ 0) (ny : y ≠ 0) (hx : σ x = x⁻¹) (hy : σ y = y⁻¹) :
    σ (R x y) = -R x y := by
  rw [map_R,hx,hy,R,R,← mul_inv,inv_div_inv,← inv_div,
    invert _ (mul_ne_zero nx ny),invert _ (div_ne_zero nx ny),neg_add]

theorem tangent (nx : x ≠ 0) (nj : j ≠ 0) (nk : k ≠ 0)
    (hx : σ x = x⁻¹) (hj : σ j = j⁻¹) (hk : σ k = k⁻¹) :
    σ (R x j - R x k) = -(R x j - R x k) := by
  rw [map_sub,negative nx nj hx hj,negative nx nk hx hk]
  ring

end Sign

#print axioms C_inv
#print axioms map_C
#print axioms fixed_delta
#print axioms fixed_C
#print axioms fixed
#print axioms negative
#print axioms tangent

end
end Proofs.Beal.VariableOrbitRankInfinitySign
