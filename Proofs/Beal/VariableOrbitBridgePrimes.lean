module

public import Proofs.Beal.VariableOrbitOddAuxPrimeCount
import Mathlib.Tactic

/-! # A lower bound for both prime intervals -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgePrimes
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Topology
open VariableOrbitOddAuxPrimeCount (count progression)

def box (x : ℕ) : Finset ℕ := (Ioc x (2*x)).filter (fun n => n.Prime ∧ n%4=3)

def allBox (x : ℕ) : Finset ℕ := (Ioc x (2*x)).filter Nat.Prime

theorem sub (x : ℕ) : box x ⊆ allBox x := by
  intro n h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem all_le (x : ℕ) : (allBox x).card ≤ x := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Ioc]
  omega

def A (x : ℕ) : ℕ := count (fun n => n ≡ 3 [MOD 4]) x

theorem split (x : ℕ) : A x + (box x).card = A (2*x) := by
  let F := fun n : ℕ => n.Prime ∧ n%4=3
  have id (n : ℕ) : A n = ((Ioc 0 n).filter F).card := by
    unfold A count
    rw [Nat.floor_natCast]
    congr 1
    ext m
    simp only [mem_filter, F, Nat.ModEq]
    norm_num
  rw [id,id,← card_union_of_disjoint (show Disjoint ((Ioc 0 x).filter F) (box x) from by
    rw [disjoint_left]
    intro n h k
    have := mem_Ioc.mp (mem_filter.mp h).1
    have := mem_Ioc.mp (mem_filter.mp k).1
    omega)]
  congr 1
  ext n
  simp only [box,F,mem_union,mem_filter,mem_Ioc]
  grind

theorem interval : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 5*(box x).card*Real.log x := by
  have lim : Tendsto (fun x : ℕ => (A x:ℝ)*Real.log x/x) atTop (𝓝 (1/2:ℝ)) := by
    have h := (progression (show Nat.Coprime 3 4 by decide)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [A, Function.comp_def, show Nat.totient 4 = 2 by decide,
      Nat.cast_ofNat, one_div] using h
  have bds : ∀ᶠ x : ℕ in atTop, 9*(x:ℝ) ≤ 20*A x*Real.log x ∧
      20*(A x:ℝ)*Real.log x ≤ 11*x := by
    filter_upwards [lim.eventually (Ioi_mem_nhds (by norm_num : (9:ℝ)/20 < 1/2)),
      lim.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)/2 < 11/20)),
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
  have extra := mul_le_mul_of_nonneg_left grow (Nat.cast_nonneg (α:=ℝ) (A (2*x)))
  have eq : (A x:ℝ)+(box x).card = A (2*x) := by exact_mod_cast split x
  rw [←eq] at lo extra
  linarith

theorem bound (m : ℕ) : ∀ᶠ t : ℕ in atTop, t^m ≤ (box (t^(m+1))).card := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp interval
  have lim : Tendsto (fun t : ℕ => Real.log t/(t:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (Iio_mem_nhds (show (0:ℝ)<1/(5*(m+1:ℝ)) by positivity)),
      eventually_ge_atTop N,eventually_gt_atTop 1] with t log h ht
  have tp : (0:ℝ)<t := by positivity
  have z := (div_lt_div_iff₀ tp (show (0:ℝ)<5*(m+1:ℝ) by positivity)).mp log
  have b := hn (t^(m+1)) (h.trans (Nat.le_self_pow (by omega) t))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one,pow_succ] at b
  have l := mul_le_mul_of_nonneg_left z.le
    (Nat.cast_nonneg (α:=ℝ) (box (t^(m+1))).card)
  have e : (t:ℝ)^m ≤ (box (t^(m+1))).card :=
    le_of_mul_le_mul_right (by linarith) tp
  exact_mod_cast e

#print axioms bound

end
end Proofs.Beal.VariableOrbitBridgePrimes
