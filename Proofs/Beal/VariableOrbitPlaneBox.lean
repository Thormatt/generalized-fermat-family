module

public import Proofs.Beal.VariableOrbitNearLeft
import all Proofs.Beal.VariableOrbitNearClasses
import Mathlib.Tactic

/-! # Initial rectangles of prime pairs in fixed progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPlaneBox
noncomputable section

open Filter Finset
open scoped Topology
open VariableOrbitNearRoot (u)
open VariableOrbitOddAuxPrimeCount (count progression)
set_option maxHeartbeats 1200000

def primes (M s X : ℕ) : Finset ℕ := (Icc 1 X).filter fun p => p.Prime ∧ p ≡ s [MOD M]

def space (M N s r X : ℕ) : Finset (ℕ × ℕ) := primes M s X ×ˢ primes N r X

theorem mem {M s X p : ℕ} : p ∈ primes M s X ↔ p.Prime ∧ p ≤ X ∧ p ≡ s [MOD M] := by
  rw [primes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.pos,h.2.1⟩,h.1,h.2.2⟩⟩

theorem card (M s X : ℕ) : (primes M s X).card = count (fun n => n ≡ s [MOD M]) X := by
  rw [primes,count,Nat.floor_natCast]
  congr 1
  ext n
  simp only [mem_filter,mem_Icc,mem_Ioc,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

variable {M s : ℕ} [NeZero M]

theorem interval (co : s.Coprime M) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) ≤ 5*M.totient*(primes M s X).card*Real.log X := by
  have pos : (0:ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have lim := ((progression co).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (M.totient:ℝ)
  rw [mul_inv_cancel₀ pos.ne'] at lim
  filter_upwards [lim.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/5 < 1)),
    eventually_gt_atTop 0] with X lo xp
  simp only [Function.comp_def,←mul_div_assoc] at lo
  have h := (lt_div_iff₀ (show (0:ℝ)<X by positivity)).mp lo
  rw [card]
  linarith

theorem all (K : ℕ) (pos : 0<K) (co : s.Coprime M) :
    ∀ᶠ X : ℕ in atTop, X ≤ u K X * (primes M s X).card := by
  filter_upwards [interval co,VariableOrbitNearClasses.small K pos 1 M.totient,
    eventually_ge_atTop 1] with X h b xp
  rw [pow_one] at b
  have lg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast xp)
  have c : 5*(M.totient:ℝ)*Real.log X ≤ u K X := by
    have nn : 0 ≤ (M.totient:ℝ)*Real.log X := by positivity
    linarith
  have le : (X:ℝ) ≤ (u K X:ℝ)*(primes M s X).card := calc
    _ ≤ _ := h
    _ = 5*(M.totient:ℝ)*Real.log X*(primes M s X).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)
  exact_mod_cast le

#print axioms mem
#print axioms card
#print axioms interval
#print axioms all

end
end Proofs.Beal.VariableOrbitPlaneBox
