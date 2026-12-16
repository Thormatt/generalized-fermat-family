module

public import Proofs.Beal.VariableOrbitOddAuxPrimeCount
import Mathlib.Tactic

/-! # Relative natural density one in every reduced prime progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddAuxNatural
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

open VariableOrbitOddAuxPrimeCount
open VariableOrbitOddAuxCount (Rare)
variable {P : ℕ → Prop}

theorem density (rare : Rare P) :
    Tendsto (fun x : ℝ => (count P x:ℝ)*Real.log x/x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨M,hm,_,S,hS,hit⟩ := rare 1 one_pos ε he
  let : NeZero M := ⟨hm.ne'⟩
  let T := S.filter IsUnit
  have hit' (n : ℕ) (hn : n.Prime) (lt : M<n) (p : P n) : (n:ZMod M) ∈ T := by
    refine mem_filter.mpr ⟨hit n hn lt p,?_⟩
    exact (ZMod.isUnit_iff_coprime _ _).mpr (hn.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hm lt))
  have small : (T.card:ℝ)/(M.totient:ℝ) < ε := by
    rw [div_lt_iff₀ (show (0:ℝ)<M.totient by exact_mod_cast Nat.totient_pos.mpr hm)]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_filter_le _ _)) hS
  have lim := sieve_limit T (fun _ h => (mem_filter.mp h).2)
  filter_upwards [eventually_gt_atTop 1,lim.eventually (gt_mem_nhds small)] with x hx lt
  have lg := Real.log_pos hx
  have px := zero_lt_one.trans hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (scaled T hit' hx) lt

variable {M a : ℕ} [NeZero M]

theorem surviving (rare : Rare P) (ha : a.Coprime M) :
    Tendsto (fun x : ℝ => (count (fun n => n ≡ a [MOD M] ∧ ¬P n) x : ℝ) * Real.log x / x)
      atTop (𝓝 (M.totient:ℝ)⁻¹) := by
  have small : Rare (fun n => n ≡ a [MOD M] ∧ P n) :=
    VariableOrbitOddAuxCount.mono rare (fun _ _ h => h.2)
  have t := (progression ha).sub (density small)
  rw [sub_zero] at t
  refine t.congr fun x => ?_
  rw [←VariableOrbitOddAuxPrimeCount.split P (fun n => n ≡ a [MOD M]),Nat.cast_add,
    add_mul,add_div,add_sub_cancel_left]

theorem relative (rare : Rare P) (ha : a.Coprime M) :
    Tendsto (fun x : ℝ => (count (fun n => n ≡ a [MOD M] ∧ ¬P n) x : ℝ) /
      (count (fun n => n ≡ a [MOD M]) x : ℝ)) atTop (𝓝 1) := by
  have pos : 0 < (M.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M))
  have t := (surviving rare ha).div (progression ha) pos.ne'
  rw [div_self pos.ne'] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Pi.div_apply,div_div_div_cancel_right₀ (zero_lt_one.trans hx).ne',mul_div_mul_right _ _
    (Real.log_pos hx).ne']

#print axioms density
#print axioms surviving
#print axioms relative

end
end Proofs.Beal.VariableOrbitOddAuxNatural
