module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Choosing the exponent cutoff with room for the logarithmic losses -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitMassLog
noncomputable section

open Filter
open scoped Topology
set_option maxHeartbeats 1200000

private theorem growth : ∀ᶠ j : ℕ in atTop, 6*66^4*(j:ℝ)^16 ≤ 2^j := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 16
    (show (1:ℝ)<2 by norm_num)).const_mul (6*66^4)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds zero_lt_one)] with j h
  rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at h
  exact h

private theorem budget {t j : ℕ} (tp : 0<t) (jp : 0<j) (hi : t < 2^(j^4))
    (gap : 6*66^4*(j:ℝ)^16 ≤ 2^j) :
    3*(1+Real.log ((2*t^64:ℕ):ℝ))^4 ≤ (2:ℝ)^(j-1) := by
  have lx : 0 ≤ Real.log ((2*t^64:ℕ):ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by positivity : 0 < 2*t^64)
  have ld : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lt : Real.log t ≤ (j:ℝ)^4 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<t)
      (by exact_mod_cast hi.le : (t:ℝ) ≤ (2:ℝ)^(j^4))
    rw [Real.log_pow,Nat.cast_pow] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) ld)
  have le : 1+Real.log ((2*t^64:ℕ):ℝ) ≤ 66*(j:ℝ)^4 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
    push_cast
    linarith [one_le_pow₀ j1 (n:=4)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  calc
    _ ≤ 2*(3*(66*(j:ℝ)^4)^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) le _) (by norm_num)) (by norm_num)
    _ = 6*66^4*(j:ℝ)^16 := by ring
    _ ≤ 2^j := gap
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel jp]

theorem bound : ∀ᶠ t : ℕ in atTop, ∃ a : ℕ,
    4 ≤ a ∧ 2^(a^4) ≤ t ∧ 3*(1+Real.log ((2*t^64:ℕ):ℝ))^4 ≤ (2:ℝ)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp growth
  filter_upwards [eventually_ge_atTop (2^((N+4)^4) : ℕ)] with t big
  have tp : 0<t := lt_of_lt_of_le (by positivity) big
  have ex : ∃ j : ℕ, t < 2^(j^4) := ⟨t,Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) t))⟩
  let j := Nat.find ex
  have hi : t < 2^(j^4) := Nat.find_spec ex
  have lo : N+4 < j := by
    by_contra! le
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left le 4)).trans big)
  exact ⟨j-1,by omega,le_of_not_gt (Nat.find_min ex (show j-1<j by omega)),
    budget tp (by omega) hi (hN j (by omega))⟩

#print axioms bound

end
end Proofs.Beal.VariableOrbitMassLog
