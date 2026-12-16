module

public import Proofs.Beal.VariableOrbitBernoulliRational
import Mathlib.Tactic

/-! # A uniform integral scale for rational moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeEntry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableOrbitBernoulliRational (entry)

/-- Common scale for all coefficients before the discrete Fourier transform. -/
def Small (p C D : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, (z:ℚ) = D*x ∧ z.natAbs ≤ p^C

private theorem size {p : ℕ} (hp : 2 ≤ p) (a : ℕ) : a ≤ p^a :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp _)

theorem scale (F : ℚ[X]) : ∃ c : ℕ, ∀ p : ℕ, 2 ≤ p →
    ∃ D : ℕ, 0 < D ∧ D ≤ p^c ∧ ∀ a : ℕ, a ≤ p → Small p c D (F.eval ((a:ℚ)/p)) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨c,h⟩ := hf
    obtain ⟨d,k⟩ := hg
    refine ⟨c+d+1,fun p hp => ?_⟩
    obtain ⟨A,u,v,w⟩ := h p hp
    obtain ⟨B,r,s,t⟩ := k p hp
    refine ⟨A*B,by positivity,?_,fun a ha => ?_⟩
    · exact (Nat.mul_le_mul v s).trans (by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨x,ex,hx⟩ := w a ha
    obtain ⟨y,ey,hy⟩ := t a ha
    refine ⟨x*B+A*y,?_,?_⟩
    · push_cast
      rw [eval_add,ex,ey]
      ring
    · apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (Nat.add_le_add (Nat.mul_le_mul hx s) (Nat.mul_le_mul v hy)).trans
        (by rw [←pow_add,←mul_two,pow_succ]; exact Nat.mul_le_mul_left _ hp)
  | monomial i r =>
    refine ⟨r.den+r.num.natAbs+i,fun p hp => ⟨r.den*p^i,
      Nat.mul_pos r.den_pos (by positivity),?_,fun a ha => ⟨r.num*a^i,?_,?_⟩⟩⟩
    · rw [pow_add]
      exact Nat.mul_le_mul_right _ ((size hp _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · have dn : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have pn : (p:ℚ) ≠ 0 := by positivity
      have nr : (r.num:ℚ) = r*r.den := (div_eq_iff dn).mp r.num_div_den
      rw [eval_monomial,div_pow]
      push_cast
      rw [nr]
      field_simp
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_add]
      exact Nat.mul_le_mul ((size hp _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.pow_le_pow_left ha _)

theorem height (n : ℕ) : ∃ c : ℕ, ∀ p : ℕ, 2 ≤ p →
    ∃ D : ℕ, 0 < D ∧ D ≤ p^c ∧ ∀ a : ℕ, a ≤ p → Small p c D (entry p n a) := by
  let F := (Polynomial.bernoulli n - C (_root_.bernoulli n)) * C (n:ℚ)⁻¹
  obtain ⟨c,h⟩ := scale F
  refine ⟨c+(n-1), fun p hp => ?_⟩
  obtain ⟨D,pos,bound,v⟩ := h p hp
  refine ⟨D,pos,bound.trans (Nat.pow_le_pow_right (by omega) (by omega)),fun a ha => ?_⟩
  obtain ⟨x,hx,small⟩ := v a ha
  refine ⟨x*p^(n-1),?_,?_⟩
  · push_cast
    rw [hx,entry]
    unfold F
    rw [eval_mul,eval_sub,eval_C,eval_C,div_eq_mul_inv _ (n:ℚ)]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul_right _ small

#print axioms scale
#print axioms height

end
end Proofs.Beal.VariableOrbitBridgeEntry
