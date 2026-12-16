module

public import Proofs.Beal.VariableOrbitPairRecurrence
import Mathlib.Tactic

/-! # Geometric convergence of the progression split through all powers of two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairLimit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter
open scoped Topology
open VariableOrbitPairRatio (share)
variable {M N s r a : ℕ} [NeZero M]
set_option maxHeartbeats 2600000

def mean (a : ℕ) : ℝ := 2/(3*2^a)

theorem step (a : ℕ) : mean a = (1/2^a + mean (a+1))/2 := by
  unfold mean
  rw [pow_succ]
  field_simp
  ring

def Levels (N r : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  ∀ {M s a : ℕ} [NeZero M], s.Coprime M → 0<a → 2^(a+1)∣M →
    s ≡ 1+2^a [MOD 2^(a+1)] →
    Tendsto (share M N s r F) atTop (𝓝 (1/(2:ℝ)^a))

theorem split_bound {x y z h u w : ℝ} (_r0 : 0<w) (l : |x-(y+z)/2| < w/8)
    (r1 : |y-h| < w/4) (r2 : |z-u| ≤ w) :
    |x-(h+u)/2| ≤ w*(3/4) := by
  rw [abs_lt] at l r1
  rw [abs_le] at r2 ⊢
  constructor <;> linarith

theorem approx {F : ℕ → ℕ → Prop} (levels : Levels N r F) (k : ℕ)
    (co : s.Coprime M) (pos : 0<a) (dv : 2^a∣M) (nd : ¬2^(a+1)∣M)
    (cls : s ≡ 1 [MOD 2^a]) :
    ∀ᶠ X : ℕ in atTop, |share M N s r F X - mean a| ≤ (3/4:ℝ)^k := by
  induction k generalizing M s a with
  | zero =>
    have lo : 0 ≤ mean a := by unfold mean;positivity
    have hi : mean a ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=a)]
    refine Eventually.of_forall fun X => ?_
    rw [pow_zero,abs_le]
    have f := VariableOrbitPairRatio.nonneg M N s r F X
    have g := VariableOrbitPairRatio.le_one M N s r F X
    constructor <;> linarith
  | succ k ih =>
    obtain ⟨t,u,ts,us,ct,cu,et,eu⟩ := VariableOrbitPairSplit.lifts co pos dv nd cls
    have l := VariableOrbitPairRecurrence.split (N:=N) (r:=r) F co pos dv ts us et eu
    have dv' : 2^(a+1) ∣ 2*M := by rw [pow_succ'];exact Nat.mul_dvd_mul_left _ dv
    have nd' : ¬ 2^(a+1+1) ∣ 2*M := by
      rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact nd
    have r1 := levels ct pos dv' et
    have r2 := ih cu (by omega : 0<a+1) dv' nd' eu
    filter_upwards [Metric.tendsto_nhds.mp l ((3/4:ℝ)^k/8) (by positivity),
      Metric.tendsto_nhds.mp r1 ((3/4:ℝ)^k/4) (by positivity),r2] with X c d b
    rw [Real.dist_eq,sub_zero] at c
    rw [Real.dist_eq] at d
    rw [step a,pow_succ]
    exact split_bound (by positivity) c d b

theorem limit {F : ℕ → ℕ → Prop} (levels : Levels N r F)
    (co : s.Coprime M) (pos : 0<a) (dv : 2^a∣M) (nd : ¬2^(a+1)∣M)
    (cls : s ≡ 1 [MOD 2^a]) :
    Tendsto (share M N s r F) atTop (𝓝 (mean a)) := by
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4)
    (by norm_num)).eventually (gt_mem_nhds ep)).exists
  filter_upwards [approx levels k co pos dv nd cls] with X h
  rw [Real.dist_eq]
  exact h.trans_lt hk

#print axioms limit

end
end Proofs.Beal.VariableOrbitPairLimit
