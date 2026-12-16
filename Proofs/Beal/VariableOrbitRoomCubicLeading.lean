module

public import Proofs.Beal.VariableOrbitRoomCubicDegree
import Mathlib.Tactic

/-! # Nonvanishing of the common third-order coefficient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicLeading
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

open VariableOrbitRoomCubicOrient (C)
open VariableOrbitRoomCubicDegree (outside good)
open VariableOrbitRankInfinityPoint (scale)

variable {K : Type*} [Field K]

private theorem quadratic (σ : K →+* K) (nz : (15:K)≠0)
    {D : K} (zero : 15*D^2-18*D+4=0) : σ (σ D)=D := by
  have e := congrArg σ zero
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero] at e
  have f : (σ D-D)*(15*(σ D+D)-18)=0 := by linear_combination e-zero
  rcases mul_eq_zero.mp f with a|a
  · rw [sub_eq_zero.mp a,sub_eq_zero.mp a]
  have b := congrArg σ a
  simp only [map_add,map_sub,map_mul,map_ofNat,map_zero] at b
  apply mul_left_cancel₀ nz
  linear_combination b-a

private theorem ratio {x : K} (h : 2*x-1≠0) :
    4/scale x = 1-((2*x-1)^2)⁻¹ := by
  unfold scale
  field_simp
  ring

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime] [CharP K q] {w : K}

theorem nonzero (hw : IsPrimitiveRoot w p) (big : 32 < p) (large : 7 ≤ q)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    {D : K} (eq : D^q = 4/scale (C w)) : -4*D+18*D^2-15*D^3 ≠ 0 := by
  obtain ⟨a,b,h⟩ := good hw big degree size
  have small (i : ℕ) (hi : 0 < i ∧ i < 7) : (i:K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q i).not.mpr (Nat.not_dvd_of_pos_of_lt hi.1 (by omega))
  have two : (2:K)≠0 := by simpa using small 2 (by decide)
  have four : (4:K)≠0 := by simpa using small 4 (by decide)
  have fifteen : (15:K)≠0 := by
    rw [show (15:K) = 3*5 by norm_num]
    exact mul_ne_zero (by simpa using small 3 (by decide)) (by simpa using small 5 (by decide))
  have nz := (VariableOrbitRankInfinityPoint.nz two a b h 0).1
  have d : D ≠ 0 := fun e => div_ne_zero four nz
    (eq.symm.trans (by rw [e,zero_pow hq.out.ne_zero]))
  intro vanish
  have z : 15*D^2-18*D+4=0 := by
    apply mul_left_cancel₀ d
    linear_combination -vanish
  let σ := frobenius K q
  let τ := σ.comp σ
  have fixed : τ D = D := quadratic σ fifteen z
  have e : τ (D^q)=D^q := by rw [map_pow,fixed]
  rw [eq,ratio h,map_sub,map_one,map_inv₀,map_pow] at e
  have sq : τ (2*C w-1)=2*C w-1 ∨ τ (2*C w-1)= -(2*C w-1) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (inv_injective (by linear_combination -e))
  have e2 : τ (τ (2*C w-1))=2*C w-1 := by
    rcases sq with u|u
    · rw [u,u]
    · rw [u,map_neg,u,neg_neg]
  simp only [map_sub,map_mul,map_ofNat,map_one] at e2
  have e4 : τ (τ (C w))=C w := mul_left_cancel₀ two (by linear_combination e2)
  apply outside hw big degree size
  change ((((C w)^q)^q)^q)^q = C w at e4
  simpa only [←pow_mul,show q*q*q*q=q^4 by ring] using e4

#print axioms nonzero

end
end Proofs.Beal.VariableOrbitRoomCubicLeading
