module

public import Proofs.Beal.VariableOrbitNearRoot
public import Proofs.Beal.VariableOrbitMassLog
public import Proofs.Beal.VariableOrbitMassExceptions
import Mathlib.Tactic

/-! # Logarithmic exception bounds at a fixed smaller power of the scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearLog
noncomputable section

open Filter Finset
open scoped Classical
open VariableOrbitNearRoot (u large scale)
set_option maxHeartbeats 1200000

theorem compare {t v K : ℕ} (a : ℕ) (tp : 0 < t) (hi : t ≤ v^(2*K)) :
    Real.log ((t^a:ℕ):ℝ) ≤ (a:ℝ)*(2*K*Real.log v) := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<t)
    (by exact_mod_cast hi : (t:ℝ) ≤ (v:ℝ)^(2*K))
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem offset {t v K : ℕ} (pos : 0<K) (tp : 0<t) (vp : 0<v)
    (hi : t ≤ v^(2*K)) :
    1+Real.log ((2*t^64:ℕ):ℝ) ≤ 2*(K:ℝ)*(1+Real.log ((2*v^64:ℕ):ℝ)) := by
  have h := compare 64 tp hi
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast pos
  have x := le_mul_of_one_le_left
    (show (0:ℝ) ≤ 1 + Real.log 2 from add_nonneg zero_le_one (Real.log_nonneg (by norm_num)))
    (show 1 ≤ 2*(K:ℝ) by linarith)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),show ((v^64:ℕ):ℝ)=(v:ℝ)^64 by rw [Nat.cast_pow],
    Real.log_pow]
  linarith

theorem bound (K : ℕ) (pos : 0<K) :
    ∀ᶠ t : ℕ in atTop, let X := 2*t^64;
      (#{n ∈ Icc 1 X | u K t * Monoid.exponent (ZMod n)ˣ < n} : ℝ) *
      (1+Real.log X)^2 ≤ (2*(K:ℝ))^4 * X := by
  filter_upwards [(large K pos).eventually VariableOrbitMassLog.bound, scale K pos,
    eventually_ge_atTop 1,(large K pos).eventually (eventually_ge_atTop 1)] with t data sc tp vp
  obtain ⟨a,low,cut,gap⟩ := data
  let X := 2*t^64
  have xp : 0 < X := by unfold X; positivity
  have nonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
  have b : 3*(1+Real.log X)^4 ≤ (2*(K:ℝ))^4 * 2^a := calc
    _ ≤ 3 * (2*(K:ℝ)*(1+Real.log ((2*(u K t)^64:ℕ):ℝ)))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (offset pos tp vp sc.2) _)
        (by norm_num)
    _ = (2*(K:ℝ))^4 * (3*(1+Real.log ((2*(u K t)^64:ℕ):ℝ))^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)
  have h := VariableOrbitMassExceptions.bound xp cut low
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg (1+Real.log X))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (X:ℝ)*(3*(1+Real.log X)^4) := by ring
    _ ≤ (X:ℝ)*((2*(K:ℝ))^4*2^a) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

#print axioms compare
#print axioms bound

end
end Proofs.Beal.VariableOrbitNearLog
