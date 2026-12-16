module

public import Proofs.Beal.VariableOrbitPlaneBox
import Mathlib.Tactic

/-! # Prime counts in a progression and its two lifts -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairRatio
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (space primes)
set_option maxHeartbeats 1000000

def share (M N s r : ℕ) (F : ℕ → ℕ → Prop) (X : ℕ) : ℝ :=
  (#{x ∈ space M N s r X | F x.1 x.2}:ℝ) / (space M N s r X).card

theorem nonneg (M N s r : ℕ) (F : ℕ → ℕ → Prop) (X : ℕ) : 0 ≤ share M N s r F X := by
  unfold share
  positivity

theorem le_one (M N s r : ℕ) (F : ℕ → ℕ → Prop) (X : ℕ) : share M N s r F X ≤ 1 := by
  unfold share
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

theorem cop {M s t : ℕ} (co : s.Coprime M) (even : 2∣M) (sub : t ≡ s [MOD M]) :
    t.Coprime (2*M) := by
  have c : t.Coprime M := sub.gcd_eq.trans co
  exact Nat.coprime_mul_iff_right.mpr ⟨c.of_dvd_right even,c⟩

theorem ratio {M N s t : ℕ} [NeZero M] [NeZero N] (co : s.Coprime M) (ct : t.Coprime N) :
    Tendsto (fun X => ((primes N t X).card:ℝ)/(primes M s X).card)
      atTop (𝓝 ((M.totient:ℝ)/N.totient)) := by
  have lim {D a : ℕ} [NeZero D] (h : a.Coprime D) :
      Tendsto (fun X : ℕ => ((primes D a X).card:ℝ)*Real.log X/X) atTop (𝓝 (D.totient:ℝ)⁻¹) := by
    simp only [VariableOrbitPlaneBox.card]
    exact (VariableOrbitOddAuxPrimeCount.progression h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tp : 0<M.totient := Nat.totient_pos.mpr (NeZero.pos M)
  have l := (lim ct).div (lim co) (by positivity)
  rw [inv_div_inv] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X h
  have xp : (1:ℝ) < X := by exact_mod_cast h
  rw [Pi.div_apply,div_div_div_cancel_right₀ (zero_lt_one.trans xp).ne',
    mul_div_mul_right _ _ (Real.log_pos xp).ne']

theorem half {M s t : ℕ} [NeZero M] (co : s.Coprime M) (even : 2∣M)
    (sub : t ≡ s [MOD M]) :
    Tendsto (fun X => ((primes (2*M) t X).card:ℝ)/(primes M s X).card)
      atTop (𝓝 (1/2)) := by
  have h := ratio co (cop co even sub)
  have tp : 0<M.totient := Nat.totient_pos.mpr (NeZero.pos M)
  rw [Nat.totient_mul_of_dvd even,Nat.cast_mul,Nat.cast_two,
    show (M.totient:ℝ)/(2*(M.totient:ℝ)) = 1/2 by field_simp] at h
  exact h

#print axioms ratio
#print axioms half

end
end Proofs.Beal.VariableOrbitPairRatio
