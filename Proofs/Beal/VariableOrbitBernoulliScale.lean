module

public import Proofs.Beal.VariableOrbitBernoulliProduct
public import Proofs.Beal.VariableOrbitBernoulliDeterminant
import Mathlib.Tactic

/-! # Exact scale between the rational odd Bernoulli product and the short determinant -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBernoulliScale
noncomputable section
open Finset
open VariableOrbitBernoulliIntegral (Red)
open VariableOrbitBernoulliRational (generalized reduction)
open VariableOrbitProgressionDeterminant (D)
open VariableOrbitBernoulliDeterminant (num)
variable {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem reduce_prod {ι : Type*} (s : Finset ι) {f : ι → ℚ} {g : ι → ZMod q}
    (h : ∀ i ∈ s, Red q (f i) (g i)) : Red q (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Red.one (q := q))
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def value (p q : ℕ) [Fact p.Prime] : ℚ :=
  ∏ j ∈ range ((q-1)/2), generalized p (2*j+1) / ((2*j+1 : ℕ):ℚ)

variable (ne : p≠q) (safe : p=2*r+1) (ro : Odd r) (odd : Odd q)
    {g : ZMod q} (hg : IsPrimitiveRoot g (q-1))
local notation "F" => ZMod q
local notation "m" => ((q-1)/2)
include ne safe ro odd hg

/-- Exact reduction of all odd degrees 1 through q−2. The sign and power of
p apply equally to reciprocal and nonreciprocal residues of p modulo q. -/
theorem product :
    Red q (∏ j ∈ range m, generalized p (2*j+1) / ((2*j+1 : ℕ):ℚ))
      ((2 * (legendreSym p q : F))^m * (p:F)^(m*(m-1)) * (D p odd g : F)) := by
  rw [←VariableOrbitBernoulliProduct.product ne safe ro odd hg]
  apply reduce_prod
  intro j hj
  have b := mem_range.mp hj
  exact reduction ne (by omega) (by omega) safe ro

/-- Explicit numerator formula, including the denominator unit condition. -/
theorem numerator :
    ((value p q).num:F) =
      (2 * (legendreSym p q : F))^m * (p:F)^(m*(m-1)) * (D p odd g : F) * (value p q).den
    ∧ ((value p q).den:F) ≠ 0 :=
  num (product ne safe ro odd hg)

theorem criterion :
    (¬ (q:ℤ) ∣ (value p q).num) ↔ ¬ (q:ℤ) ∣ D p odd g := by
  have sign : (legendreSym p q : F) ≠ 0 := by
    rw [←VariableOrbitBernoulliProduct.character safe ne]
    exact VariableOrbitGeneralIntervals.nz ne r
  have unit : (2 * (legendreSym p q : F))^m * (p:F)^(m*(m-1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero (VariableOrbitProgressionConvolution.two_ne odd) sign))
      (pow_ne_zero _ (VariableOrbitUniversalCut.prime_ne ne))
  rw [value,VariableOrbitBernoulliDeterminant.nonzero (product ne safe ro odd hg),
    mul_ne_zero_iff,and_iff_right unit,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]

#print axioms reduce_prod
#print axioms product
#print axioms numerator
#print axioms criterion

end
end Proofs.Beal.VariableOrbitBernoulliScale
