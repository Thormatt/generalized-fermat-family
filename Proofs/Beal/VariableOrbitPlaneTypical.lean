module

public import Proofs.Beal.VariableOrbitPlaneLeft
import Mathlib.Tactic

/-! # Almost every prime up to X has large unit-group exponent at its predecessor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneTypical
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u)
open VariableOrbitMassPairs (Good)
open VariableOrbitPlaneBox (primes)

theorem rate (K : ℕ) (pos : 0<K) {M s : ℕ} [NeZero M] (co : s.Coprime M) :
    ∀ᶠ X : ℕ in atTop,
      (#{p ∈ primes M s X | ¬Good p (u K X)}:ℝ) / (primes M s X).card ≤
      (5*(2*(K:ℝ))^4*M.totient)/Real.log X := by
  filter_upwards [VariableOrbitPlaneLeft.bound K pos,VariableOrbitPlaneBox.interval co,
    VariableOrbitPlaneBox.all K pos co,eventually_gt_atTop 1] with X exc h many xp
  let P := primes M s X
  let S := {p ∈ P | ¬Good p (u K X)}
  have pp : 0 < P.card := Nat.pos_of_ne_zero fun z => by
    change X ≤ u K X * P.card at many
    rw [z,mul_zero] at many
    omega
  have lp : 0 < Real.log X := Real.log_pos (by exact_mod_cast xp)
  apply (div_le_div_iff₀ (by exact_mod_cast pp) lp).mpr
  apply le_of_mul_le_mul_right _ lp
  calc
    _ = (S.card:ℝ)*(Real.log X)^2 := by rw [mul_assoc,←sq]
    _ ≤ (S.card:ℝ)*(1+Real.log X)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le (by linarith) 2) (by positivity)
    _ ≤ (2*(K:ℝ))^4 * X := exc M s
    _ ≤ (2*(K:ℝ))^4 * (5*M.totient*P.card*Real.log X) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem bound (K : ℕ) (pos : 0<K) {M s : ℕ} [NeZero M] (co : s.Coprime M) :
    Tendsto (fun X : ℕ =>
      (#{p ∈ primes M s X | ¬Good p (u K X)}:ℝ) / (primes M s X).card) atTop (𝓝 0) := by
  have upper : Tendsto (fun X : ℕ =>
      (5*(2*(K:ℝ))^4*M.totient)/Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun X => div_nonneg (by positivity) (by positivity)) (rate K pos co)

#print axioms rate
#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneTypical
