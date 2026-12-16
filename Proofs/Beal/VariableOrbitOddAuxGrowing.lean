module

public import Proofs.Beal.VariableOrbitOddAuxNatural
import Mathlib.Tactic

/-! # A growing finite family with a negligible exceptional set of primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddAuxGrowing
open Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

open VariableOrbitOddAuxPrimeCount (count)
open VariableOrbitOddAuxCount (Rare)

def Negligible (P : ℕ → Prop) : Prop :=
  Tendsto (fun x : ℝ => (count P x:ℝ)*Real.log x/x) atTop (𝓝 0)

/-- Index of the last applicable estimate. The cap at n makes this well-defined
even if multiple thresholds coincide. -/
def cutoff (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun i => T i ≤ n) n

theorem mono (T : ℕ → ℕ) : Monotone (cutoff T) :=
  fun _ _ h => Nat.findGreatest_mono (fun _ hn => hn.trans h) h

theorem growth (T : ℕ → ℕ) : Tendsto (cutoff T) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (T b)] with n nb nt
  exact Nat.le_findGreatest nb nt

theorem applied (T : ℕ → ℕ) {x : ℝ} (h : (T 0:ℝ)≤x) :
    (T (cutoff T ⌊x⌋₊):ℝ) ≤ x := by
  have hn := (Nat.cast_nonneg _).trans h
  apply (Nat.le_floor_iff hn).mp
  exact Nat.findGreatest_spec (P:=fun i => T i ≤ ⌊x⌋₊) (Nat.zero_le ⌊x⌋₊) (Nat.le_floor h)

theorem bounded {P Q : ℕ → Prop} {x : ℝ} (hx : 1<x)
    (inc : ∀ n : ℕ, n ≤ ⌊x⌋₊ → P n → Q n) :
    (count P x:ℝ)*Real.log x/x ≤ (count Q x:ℝ)*Real.log x/x := by
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans hx.le)
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx.le)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨range,pr,p⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨range,pr,inc n (mem_Ioc.mp range).2 p⟩

theorem subset {P Q : ℕ → Prop} (neg : Negligible Q) (inc : ∀ n, P n → Q n) :
    Negligible P := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds neg ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx.le))
      (zero_le_one.trans hx.le)
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact bounded hx fun n _ => inc n

/-- Select the growth rate once, with no prescribed congruence class. -/
theorem diagonal (B : ℕ → ℕ → Prop) (inc : ∀ i j : ℕ, i≤j → ∀ p, B i p → B j p)
    (bad : ∀ i, Rare (B i)) :
    ∃ Q : ℕ → ℕ, Monotone Q ∧ Tendsto Q atTop atTop ∧
      Negligible (fun p => B (Q p) p) := by
  have h (i : ℕ) : ∃ N : ℕ, ∀ x : ℝ, (N:ℝ) ≤ x →
      (count (B i) x:ℝ)*Real.log x/x < 1/((i:ℝ)+1) := by
    obtain ⟨t,ht⟩ := eventually_atTop.1 ((VariableOrbitOddAuxNatural.density (bad i)).eventually
      (gt_mem_nhds (show (0:ℝ)<1/((i:ℝ)+1) by positivity)))
    exact ⟨⌈t⌉₊,fun x hx => ht x ((Nat.le_ceil t).trans hx)⟩
  choose T est using h
  let Q := cutoff T
  have lim := growth T
  refine ⟨Q,mono T,lim,?_⟩
  have upper : Tendsto (fun x : ℝ => 1/((Q ⌊x⌋₊:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (lim.comp tendsto_nat_floor_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx.le))
      (zero_le_one.trans hx.le)
  · filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (T 0:ℝ)] with x hx t
    exact (bounded hx (fun n hn => inc (Q n) _ (mono T hn) n)).trans
      (est (Q ⌊x⌋₊) x (applied T t)).le

#print axioms subset
#print axioms diagonal

end
end Proofs.Beal.VariableOrbitOddAuxGrowing
