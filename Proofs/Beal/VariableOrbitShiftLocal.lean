module

public import Proofs.Beal.VariableParameters
import all Proofs.Beal.VariableParameters
import Mathlib.Tactic

/-! # The leading axis multiplier in the full residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftLocal
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCusp
variable {R K : Type*} [CommRing R] [Field K] {π : R →+* K}
variable {q g m : ℕ} {x d : R} {S : R → R}
variable [Fact q.Prime] [CharP K q]
variable [IsDomain R] [CharZero R] [IsAdicComplete (Ideal.span {(q:R)}) R]

theorem parameter (hg : 2*g+1=q) (hgpos : 0<g) (surj : Function.Surjective π)
    (ker : ∀ r, π r = 0 ↔ (q:R) ∣ r) (hd : (q:R) ∣ x^q+d)
    (hs : ∀ t, (S t)^2 = (radicand q x d).eval t) (hr : ∀ t, (q:R) ∣ S t - 1)
    {δ v Y Y₀ ε c : R} (nd : π δ ≠ 0) (e : ε^2 = 1)
    (y₀ : Y₀*2 = ε*δ^(g+1)) (y : π Y = π Y₀)
    (curve : Y^2 = (δ*v)^q + d) (curve₀ : Y₀^2 = δ^q + d)
    (depth : v^q = 1 - δ*(q:R)^(m+1)*c) :
    ∃ (t t₀ r : R), t-t₀ = (q:R)^m*r ∧
      t ≠ 0 ∧ t₀ ≠ 0 ∧ (δ*v-x)*t^2 = 1 ∧ Y*t^q = S t ∧
      (δ-x)*t₀^2 = 1 ∧ Y₀*t₀^q = S t₀ ∧
      ∀ j < g, π r * π t₀^(2*j) = (π ε * π c)*axisTarget g (π δ) (π x) j := by
  have re : π ε ^ 2 = 1 := by rw [← map_pow, e, map_one]
  have ne : π ε ≠ 0 := by intro h; simp [h] at re
  have ry := congrArg π y₀
  rw [map_mul, map_ofNat, map_mul, map_pow] at ry
  have ny : π Y₀ ≠ 0 := by
    intro h
    rw [h, zero_mul] at ry
    exact mul_ne_zero ne (pow_ne_zero _ nd) ry.symm
  have point {A B : R} (h : B^2 = A^q+d) (hb : π B ≠ 0) :
      ∃ t : R, t ≠ 0 ∧ (A-x)*t^2 = 1 ∧ B*t^q = S t ∧ π B*(π t)^q=1 := by
    simpa only [one_pow,mul_one,one_mul] using inverse_parameter hg surj ker hd hs hr
      (A:=A) (U:=1) (by simpa only [one_pow,mul_one] using h) hb
  obtain ⟨t,nt,xt,yt,rt⟩ := point curve (y ▸ ny)
  obtain ⟨t₀,nt₀,xt₀,yt₀,rt₀⟩ := point curve₀ ny
  have eq : π t = π t₀ := by
    rw [y] at rt
    exact (frobenius K q).injective (mul_left_cancel₀ ny (rt.trans rt₀.symm))
  have n : π t₀ ≠ 0 := by intro h; rw [h, zero_pow (by omega), mul_zero] at rt₀; exact zero_ne_one rt₀
  obtain ⟨r,diff,rr⟩ := parameter_difference hg surj ker depth xt xt₀ eq n
  refine ⟨t,t₀,r,diff,nt,nt₀,xt,yt,xt₀,yt₀,?_⟩
  · apply axis_moments hg hgpos nd re _ _ rr
    · rw [← ry, mul_right_comm, rt₀, one_mul]
    · simpa only [map_mul, map_sub, map_pow, map_one] using congrArg π xt₀


#print axioms parameter

end
end Proofs.Beal.VariableOrbitShiftLocal
