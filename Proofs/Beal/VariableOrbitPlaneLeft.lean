module

public import Proofs.Beal.VariableOrbitPlaneBox
import all Proofs.Beal.VariableOrbitNearLog
import Mathlib.Tactic

/-! # Cost of the small-exponent condition on the full interval of primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneLeft
noncomputable section

open Filter Finset
open scoped Classical
open VariableOrbitNearRoot (u large scale)
open VariableOrbitMassPairs (Good)
open VariableOrbitPlaneBox (primes mem)
set_option maxHeartbeats 1400000

theorem bound (K : ℕ) (pos : 0<K) :
    ∀ᶠ X : ℕ in atTop, ∀ M s : ℕ,
      (#{p ∈ primes M s X | ¬Good p (u K X)}:ℝ) *
      (1+Real.log X)^2 ≤ (2*(K:ℝ))^4 * X := by
  filter_upwards [(large K pos).eventually VariableOrbitMassLog.bound, scale K pos,
    eventually_ge_atTop 1,(large K pos).eventually (eventually_ge_atTop 1)] with X data sc xp vp
  intro M s
  obtain ⟨a,low,cut,gap⟩ := data
  let T := {n ∈ Icc 1 X | u K X * Monoid.exponent (ZMod n)ˣ < n}
  have card : #{p ∈ primes M s X | ¬Good p (u K X)} ≤ T.card := by
    refine card_le_card_of_injOn (fun p => p-1) ?_ ?_
    · intro p hp
      obtain ⟨pr,hi,_⟩ := mem.mp (mem_filter.mp hp).1
      have lo := pr.two_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
        lt_of_not_ge (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := (mem.mp (mem_filter.mp hp).1).1.two_le
    have := (mem.mp (mem_filter.mp hq).1).1.two_le
    dsimp at eq
    omega
  have nonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
  have le : X ≤ 2*X^64 := by
    have := Nat.le_self_pow (by decide : 64≠0) X
    omega
  have big : 1+Real.log X ≤ 2*(K:ℝ)*(1+Real.log ((2*(u K X)^64:ℕ):ℝ)) := by
    refine le_trans ?_ (VariableOrbitNearLog.offset pos xp vp sc.2)
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast le))
  have b : 3*(1+Real.log X)^4 ≤ (2*(K:ℝ))^4 * 2^a := calc
    _ ≤ 3 * (2*(K:ℝ)*(1+Real.log ((2*(u K X)^64:ℕ):ℝ)))^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big _) (by norm_num)
    _ = (2*(K:ℝ))^4 * (3*(1+Real.log ((2*(u K X)^64:ℕ):ℝ))^4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)
  have h := (Nat.cast_le (α:=ℝ) |>.mpr card).trans
    (VariableOrbitMassExceptions.bound xp cut low)
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg (1+Real.log X))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (X:ℝ)*(3*(1+Real.log X)^4) := by ring
    _ ≤ (X:ℝ)*((2*(K:ℝ))^4*2^a) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

#print axioms bound

end
end Proofs.Beal.VariableOrbitPlaneLeft
