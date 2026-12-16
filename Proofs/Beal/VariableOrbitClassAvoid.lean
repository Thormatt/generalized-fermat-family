module

public import Proofs.Beal.VariableOrbitClassPositive
public import Proofs.Beal.VariableOrbitClassTail
import Mathlib.Tactic

/-! # Every ideal class avoids any set of primes with summable reciprocal norms -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitClassAvoid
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

open VariableOrbitClassDensity (density factor)
open VariableOrbitClassPositive (lower tail)

/-- There is an integral representative of every class using only allowed prime factors.
The excluded set need not be finite. -/
theorem exists_ideal (summ : Summable (factor (bad:=bad))) (C : Cl) :
    ∃ I : I₀, ClassGroup.mk0 I=C ∧ ∀ P : ↥bad, ¬ prime P.val ∣ I := by
  by_contra! all
  obtain ⟨M,pos,max⟩ := VariableOrbitClassLinear.bound K
  obtain ⟨d,pd,S,low⟩ := lower summ
  obtain ⟨A,out⟩ := tail summ (div_pos (half_pos pd) pos)
  let F := S ∪ A
  have ub : ∀ᶠ s : ℝ in atTop, ((ideals F C s).card:ℝ)/s ≤ d/2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    obtain ⟨T,dis,le⟩ := VariableOrbitClassTail.bound F C hs all max
    have ht := out T (dis.mono_right (show A ⊆ F from subset_union_right))
    exact le.trans (le_of_lt ((lt_div_iff₀' pos).mp ht))
  have a := le_of_tendsto (VariableOrbitClassDensity.limit F C) ub
  have b : d ≤ density F := low F (subset_union_left)
  exact (half_lt_self pd).not_ge (b.trans a)

#print axioms exists_ideal

end
end Proofs.Beal.VariableOrbitClassAvoid
