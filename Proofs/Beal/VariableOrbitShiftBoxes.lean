module

public import Proofs.Beal.VariableOrbitBridgePrimes
import Mathlib.Tactic

/-! # Prime counts on dyadic intervals in any fixed reduced class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftBoxes
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Topology
open VariableOrbitOddAuxPrimeCount (count progression)
open VariableOrbitBridgePrimes (allBox)

def box (M s x : ℕ) : Finset ℕ := {p ∈ allBox x | p ≡ s [MOD M]}

private def A (M s x : ℕ) : ℕ := count (fun n => n ≡ s [MOD M]) x

private theorem split (M s x : ℕ) :
    A M s x + (box M s x).card = A M s (2*x) := by
  let F := fun n : ℕ => n.Prime ∧ n ≡ s [MOD M]
  have id (n : ℕ) : A M s n = ((Ioc 0 n).filter F).card := by
    simp only [A,count,Nat.floor_natCast,F]
  rw [id,id,← card_union_of_disjoint (show Disjoint ((Ioc 0 x).filter F) (box M s x) from by
    rw [disjoint_left]
    intro n h k
    have := mem_Ioc.mp (mem_filter.mp h).1
    have := mem_Ioc.mp (mem_filter.mp (mem_filter.mp k).1).1
    omega)]
  congr 1
  ext n
  simp only [box,allBox,F,mem_union,mem_filter,mem_Ioc]
  grind

variable {M s : ℕ} [NeZero M]

private theorem interval (co : s.Coprime M) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 5*M.totient*(box M s x).card*Real.log x := by
  let W := fun x : ℕ => (M.totient:ℝ)*A M s x
  have pos : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have lim : Tendsto (fun x : ℕ => W x*Real.log x/x) atTop (𝓝 1) := by
    have h := ((progression co).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (M.totient:ℝ)
    simpa only [W,A,Function.comp_def,mul_inv_cancel₀ pos.ne',← mul_div_assoc,
      ← mul_assoc] using h
  have bds : ∀ᶠ x : ℕ in atTop, 9*(x:ℝ) ≤ 10*W x*Real.log x ∧
      10*W x*Real.log x ≤ 11*x := by
    filter_upwards [lim.eventually (Ioi_mem_nhds (by norm_num : (9:ℝ)/10 < 1)),
      lim.eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 11/10)),
      eventually_gt_atTop 1] with x lo hi gt
    have xp : (0:ℝ)<x := by positivity
    have l := (lt_div_iff₀ xp).mp lo
    have r := (div_lt_iff₀ xp).mp hi
    constructor <;> linarith
  obtain ⟨N,hn⟩ := eventually_atTop.mp bds
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 32] with x h hx
  have lo := (hn (2*x) (by omega)).1
  have hi := (hn x h).2
  have grow : 5*Real.log 2 ≤ Real.log x := by
    rw [← show ((5:ℕ):ℝ)=5 by norm_num,← Real.log_pow]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at lo
  have extra := mul_le_mul_of_nonneg_left grow (show 0 ≤ W (2*x) by unfold W; positivity)
  have eq : W x + M.totient*(box M s x).card = W (2*x) := by
    unfold W
    rw [← mul_add,← Nat.cast_add,split]
  rw [←eq] at lo extra
  linarith

theorem bound (co : s.Coprime M) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, t^a ≤ #{p ∈ allBox (t^(a+1)) | p ≡ s [MOD M]} := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (interval co)
  have pos : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have lim : Tendsto (fun t : ℕ => Real.log t/(t:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (Iio_mem_nhds
      (show (0:ℝ)<1/(5*M.totient*(a+1:ℝ)) by positivity)),
      eventually_ge_atTop N,eventually_gt_atTop 1] with t log h ht
  have tp : (0:ℝ)<t := by positivity
  have z := (div_lt_div_iff₀ tp (show (0:ℝ)<5*M.totient*(a+1:ℝ) by positivity)).mp log
  have b := hn (t^(a+1)) (h.trans (Nat.le_self_pow (by omega) t))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,pow_succ] at b
  have l := mul_le_mul_of_nonneg_left z.le
    (Nat.cast_nonneg (α:=ℝ) (box M s (t^(a+1))).card)
  have e : (t:ℝ)^a ≤ (box M s (t^(a+1))).card :=
    le_of_mul_le_mul_right (by linarith) tp
  exact_mod_cast e

#print axioms bound

end
end Proofs.Beal.VariableOrbitShiftBoxes
