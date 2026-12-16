module

public import Proofs.Beal.VariableOrbitNearLeft
import all Proofs.Beal.VariableOrbitShiftBoxes
import Mathlib.Tactic

/-! # Retaining prescribed progressions with a slowly growing exponent parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitNearClasses
noncomputable section

open Filter Finset
open scoped Topology Classical
open VariableOrbitShiftBoxes (box)
open VariableOrbitMassPairs (Good)
open VariableOrbitNearRoot (u large scale)
set_option maxHeartbeats 2000000

private theorem small (K : ℕ) (pos : 0<K) (a M : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      10*(M:ℝ)*Real.log ((t^a:ℕ):ℝ) ≤ (u K t:ℝ) := by
  have lim : Tendsto (fun t : ℕ => Real.log (u K t)/(u K t:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (large K pos))
  have v := lim.const_mul (10*(M:ℝ)*a*(2*K))
  rw [mul_zero] at v
  filter_upwards [v.eventually (ge_mem_nhds zero_lt_one),scale K pos,
    eventually_gt_atTop 1,(large K pos).eventually (eventually_gt_atTop 1)] with t h s tp vp
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h
  calc
    _ ≤ 10*(M:ℝ)*((a:ℝ)*(2*K*Real.log (u K t))) :=
      mul_le_mul_of_nonneg_left (VariableOrbitNearLog.compare a (by omega) s.2) (by positivity)
    _ = 10*(M:ℝ)*a*(2*K)*Real.log (u K t) := by ring
    _ ≤ _ := h

variable (K : ℕ) (pos : 0<K) {M s : ℕ} [NeZero M] (co : s.Coprime M)
include pos co

theorem double (a : ℕ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, 2*t^a ≤ u K t * (box M s (t^a)).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (VariableOrbitShiftBoxes.interval co)
  filter_upwards [eventually_ge_atTop N,small K pos a M.totient] with t high h
  let X := t^a
  let C := (box M s X).card
  have low : (X:ℝ) ≤ 5*M.totient*C*Real.log X :=
    hN X (high.trans (Nat.le_self_pow ha.ne' t))
  have b : 2*(X:ℝ) ≤ (u K t:ℝ)*C := calc
    _ ≤ 2*(5*M.totient*C*Real.log X) := mul_le_mul_of_nonneg_left low (by norm_num)
    _ = (10*(M.totient:ℝ)*Real.log X)*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  exact_mod_cast b

theorem all (a : ℕ) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, t^a ≤ u K t * (box M s (t^a)).card := by
  filter_upwards [double K pos co a ha] with t h
  omega

/-- A uniform bound for the exceptional proportion times log t. -/
theorem rate :
    ∀ᶠ t : ℕ in atTop, let P := box M s (t^64);
      (#{p ∈ P | ¬Good p (u K t)}:ℝ) * Real.log t ≤
        (10*(2*(K:ℝ))^4*M.totient)*P.card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (VariableOrbitShiftBoxes.interval co)
  filter_upwards [VariableOrbitNearLeft.bound K pos, eventually_ge_atTop N,
    eventually_gt_atTop 1] with t exc tn tp
  have grow := Nat.le_self_pow (by decide : 64≠0) t
  let X := t^64
  let P := box M s X
  let S := {p ∈ P | ¬Good p (u K t)}
  let L := Real.log X
  have lp : 0 < L := Real.log_pos (by exact_mod_cast (tp.trans_le grow))
  have log : Real.log t ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast grow)
  have a : (X:ℝ) ≤ 5*(M.totient:ℝ)*P.card*L := hN X (tn.trans grow)
  have b : (S.card:ℝ)*L^2 ≤ (2*(K:ℝ))^4 * (2*X) := exc P (filter_subset _ _)
  apply le_of_mul_le_mul_right _ lp
  calc
    _ ≤ (S.card:ℝ)*L*L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left log (by positivity)) lp.le
    _ = (S.card:ℝ)*L^2 := by ring
    _ ≤ (2*(K:ℝ))^4 * (2*X) := b
    _ ≤ (2*(K:ℝ))^4 * (2*(5*M.totient*P.card*L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by norm_num)) (by positivity)
    _ = _ := by ring

theorem supply : ∀ᶠ t : ℕ in atTop,
    t^64 ≤ u K t * #{p ∈ box M s (t^64) | Good p (u K t)} := by
  have grow : Tendsto (fun t : ℕ => Real.log (t:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C := 10*(2*(K:ℝ))^4*M.totient
  filter_upwards [double K pos co 64 (by decide),rate K pos co,
    grow.eventually (eventually_ge_atTop (2*C)),eventually_gt_atTop 1] with t rich bad high tp
  let P := box M s (t^64)
  let S := {p ∈ P | ¬Good p (u K t)}
  have lp : 0 < Real.log t := Real.log_pos (by exact_mod_cast tp)
  have half : 2*(S.card:ℝ) ≤ P.card := by
    apply le_of_mul_le_mul_right _ lp
    calc
      _ = 2*((S.card:ℝ)*Real.log t) := by ring
      _ ≤ 2*(C*P.card) := mul_le_mul_of_nonneg_left bad (by norm_num)
      _ = P.card*(2*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left high (by positivity)
  have few : 2*S.card ≤ P.card := by exact_mod_cast half
  have cut := card_filter_add_card_filter_not (s:=P) (fun p => Good p (u K t))
  unfold S at few
  have le : P.card ≤ 2*#{p ∈ P | Good p (u K t)} := by omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  exact rich.trans ((Nat.mul_le_mul_left _ le).trans_eq (mul_left_comm ..))

#print axioms double
#print axioms all
#print axioms rate
#print axioms supply

end
end Proofs.Beal.VariableOrbitNearClasses
