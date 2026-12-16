module

public import Proofs.Beal.VariableOrbitClassRemove
import Mathlib.Tactic

/-! # The same positive sieve density in every ideal class -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassDensity
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain Filter Topology Finset
open scoped nonZeroDivisors Real Classical
variable {K : Type*} [Field K] [NumberField K]
local notation "R" => 𝓞 K
local notation "I₀" => (Ideal R)⁰
local notation "X" => HeightOneSpectrum R
local notation "Cl" => ClassGroup R
open VariableOrbitClassCount
variable {bad : Set (HeightOneSpectrum (𝓞 K))}

open NumberField.Units NumberField.InfinitePlace
def mainTerm (K : Type*) [Field K] [NumberField K] : ℝ :=
  (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K) /
    (torsionOrder K * Real.sqrt |(discr K : ℝ)|)

def factor (P : ↥bad) : ℝ := (nrm (prime P.val))⁻¹

def density (S : Finset ↥bad) : ℝ := mainTerm K * ∏ P ∈ S, (1-factor P)

theorem pos (P : ↥bad) : 0 < factor P := inv_pos.mpr (nrm_pos _)
theorem small (P : ↥bad) : factor P < 1 := inv_lt_one_of_one_lt₀ (nrm_prime _)

theorem positive (S : Finset ↥bad) : 0 < density S := by
  refine mul_pos (div_pos (mul_pos (by positivity) (regulator_pos K)) ?_)
    (prod_pos fun P _ => sub_pos.mpr (small P))
  exact mul_pos (Nat.cast_pos.mpr (torsionOrder_pos K))
    (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))

theorem limit (S : Finset ↥bad) (C : Cl) :
    Tendsto (fun s : ℝ => ((ideals S C s).card : ℝ)/s) atTop (𝓝 (density S)) := by
  induction S using Finset.induction_on generalizing C with
  | empty =>
    simp only [density,prod_empty,mul_one,empty_count]
    exact NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C
  | @insert P S h ih =>
    let A := prime P.val
    have sub := (ih ((ClassGroup.mk0 A)⁻¹*C)).comp
      (tendsto_id.atTop_div_const (nrm_pos A))
    have t := (ih C).sub (sub.div_const (nrm A))
    have e : density (insert P S)=density S-density S/nrm A := by
      rw [density,prod_insert h]
      simp only [density,factor,A,div_eq_mul_inv]
      ring
    rw [e]
    apply t.congr
    intro s
    simp only [Function.comp_apply,id_eq,A]
    have r := congrArg (fun n : ℕ => (n:ℝ)) (VariableOrbitClassRemove.recurrence h C s)
    simp only [Nat.cast_add] at r
    rw [←r,div_div,div_mul_cancel₀ _ (nrm_pos _).ne',add_div,add_sub_cancel_right]

#print axioms positive
#print axioms limit

end
end Proofs.Beal.VariableOrbitClassDensity
