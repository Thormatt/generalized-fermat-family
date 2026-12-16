module

public import Proofs.Beal.VariableOrbitBernoulliBase
public import Proofs.Beal.VariableOrbitProgressionBase
import Mathlib.Tactic

/-! # The first Bernoulli polynomial and the target of any Jacobi shift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddTarget
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open MonoidAlgebra
open VariableOrbitProgressionConvolution (R M coeff_pack)
open VariableOrbitProgressionBase (read write raw read_write target output)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitBernoulliFinite (row)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "F" => ZMod q

def diff (q : ℕ) (s : U) : R p q := of (ZMod q) U s⁻¹ - 1

theorem goal (s j : U) :
    (diff q s * M p q).coeff j⁻¹ =
      ((if j=s then 1 else 0)-(if j= -s then 1 else 0)) -
      ((if j=1 then 1 else 0)-(if j= -1 then 1 else 0)) := by
  have h : (j/s)⁻¹ = s * j⁻¹ := by simp [div_eq_mul_inv]
  have f : j/s = -1 ↔ j = -s := by rw [div_eq_iff_eq_mul,neg_one_mul]
  rw [diff,sub_mul,one_mul,of_apply,coeff_sub,Finsupp.sub_apply,
    coeff_single_mul_apply,inv_inv,one_mul,←h,target,target]
  simp only [div_eq_one,f]

theorem table (s : U) (L : ℕ → ℕ) :
    Certificate q s L ↔ raw p q * read p q L = diff q s * M p q := by
  have e (j : U) :
      (raw p q * read p q L).coeff j⁻¹ = (diff q s * M p q).coeff j⁻¹ ↔
      ((∑ i : U, (i:ZMod p).val * L ((j*i:U):ZMod p).val) + (if j=1 then 1 else 0) +
      (if j= -s then 1 else 0)) ≡
      ((if j=s then 1 else 0) + (if j= -1 then 1 else 0)) [MOD q] := by
    simp only [output,raw,coeff_pack,goal,←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_sum,
      Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro t
    apply MonoidAlgebra.ext
    ext j
    simpa only [inv_inv] using (e j⁻¹).mpr (t j⁻¹)
  · intro t j
    exact (e j).mp (by rw [t])

theorem scaled (ne : p ≠ q) :
    single (1:U) (p:F) * row p q 1 = raw p q := by
  apply MonoidAlgebra.ext
  ext i
  rw [coeff_single_mul_apply,inv_one,one_mul,VariableOrbitBernoulliFinite.one,
    mul_div_cancel₀ _ (VariableOrbitUniversalCut.prime_ne ne),raw,coeff_pack]

theorem criterion (ne : p ≠ q) (s : U) :
    (∃ L, Certificate q s L) ↔ row p q 1 ∣ diff q s * M p q := by
  have unit : IsUnit (single (1:U) (p:F)) := by
    refine isUnit_iff_dvd_one.mpr ⟨single 1 (p:F)⁻¹,?_⟩
    rw [single_mul_single,one_mul,mul_inv_cancel₀ (VariableOrbitUniversalCut.prime_ne ne),one_def]
  rw [← unit.mul_left_dvd,scaled ne]
  constructor
  · rintro ⟨L,h⟩
    exact ⟨read p q L,((table s L).mp h).symm⟩
  rintro ⟨f,eq⟩
  exact ⟨write f,(table _ _).mpr (by rw [read_write,eq])⟩

#print axioms goal
#print axioms table
#print axioms criterion

end
end Proofs.Beal.VariableOrbitOddTarget
