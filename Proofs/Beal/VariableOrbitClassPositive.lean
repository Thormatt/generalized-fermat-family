module

public import Proofs.Beal.VariableOrbitClassDensity
import Mathlib.Tactic

/-! # A positive uniform lower bound after deleting primes with summable reciprocal norms -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassPositive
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

open VariableOrbitClassDensity (density factor small pos positive mainTerm)

theorem tail (summ : Summable (factor (bad:=bad))) {ε : ℝ} (h : 0 < ε) :
    ∃ S : Finset ↥bad, ∀ T, Disjoint T S → ∑ P ∈ T, factor P < ε := by
  obtain ⟨S,e⟩ := summable_iff_vanishing_norm.mp summ ε h
  exact ⟨S,fun T d => (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using e T d)⟩

theorem estimate (S : Finset ↥bad) :
    1-∑ P ∈ S, factor P ≤ ∏ P ∈ S, (1-factor P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S h ih =>
    rw [prod_insert h,sum_insert h]
    have a : 0≤∑ Q ∈ S, factor Q := sum_nonneg (fun Q _ => (pos Q).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (small P).le))
    nlinarith [mul_nonneg (pos P).le a]

theorem lower (summ : Summable (factor (bad:=bad))) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Finset ↥bad, ∀ T, S ⊆ T → d ≤ density T := by
  obtain ⟨S,e⟩ := tail summ (by norm_num : (0:ℝ) < 1/2)
  refine ⟨density S * (1/2),mul_pos (positive _) (by norm_num),S,fun T h => ?_⟩
  have a : (1/2:ℝ) ≤ ∏ P ∈ T \ S, (1-factor P) := by
    refine le_trans ?_ (estimate _)
    linarith [e (T \ S) sdiff_disjoint]
  refine (mul_le_mul_of_nonneg_left a (positive S).le).trans_eq ?_
  unfold density
  rw [mul_assoc,mul_comm (∏ P ∈ S, (1-factor P)),prod_sdiff h]

#print axioms tail
#print axioms lower

end
end Proofs.Beal.VariableOrbitClassPositive
