module

public import Proofs.Beal.VariableOrbitOddHarmonic
import Mathlib.Tactic

/-! # Evaluate one linear Frobenius digit by the residue and lift -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddEvaluation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
open VariableOrbitOddMoment (part carry)
open VariableOrbitOddHomogeneous (bin form mixed)
open VariableOrbitOddHarmonic (entry slope last)
variable {q : ℕ} [hq : Fact q.Prime] {R : Type*} [Field R] [Algebra (ZMod q) R]
    {a b A B : ℤ} (nz : (a:ZMod q) ≠ 0)
local notation "φ" => algebraMap (ZMod q) R

include nz
theorem scalar : (a:R) ≠ 0 := by
  simpa only [map_intCast] using (map_ne_zero_iff φ (algebraMap (ZMod q) R).injective).mpr nz

theorem interior (b : ℤ) (d : ZMod q) (t : R) :
    mixed q (a:R) b 1 t = (a:R) * ∑ i ∈ Ico 1 q, φ (carry q (slope q a b) d i)*t^i := by
  rw [mixed,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := congrArg φ (entry (b:=b) nz d hi)
  simp only [map_mul,map_pow,map_natCast,map_intCast] at h
  rw [mul_one,mul_pow]
  linear_combination t^i*h

theorem denom (b : ℤ) (t : R) :
    (a:R)+b*t^q = (a:R)*(1 - φ (slope q a b)*t^q) := by
  have h : (a:ZMod q)*slope q a b = -(b:ZMod q) := by rw [slope,mul_div_cancel₀ _ nz]
  have h' := congrArg φ h
  simp only [map_mul,map_neg,map_intCast] at h'
  linear_combination t^q*h'

theorem evaluation (b A B : ℤ) (t : R) (nt : (a:R)+b*t^q ≠ 0) :
    form q (a:R) b A B 1 t / (a+b*t^q) =
      (A:R)/a + part (slope q a b) (last q a b A B) t := by
  have start : (a:ZMod q)*(-last q a b A B) = B - (A:ZMod q)/a*b := by
    rw [mul_neg,last,mul_div_cancel₀ _ nz,neg_sub]
  have h := congrArg φ start
  simp only [map_mul,map_neg,map_intCast,map_div₀,map_sub] at h
  let d := last q a b A B
  let u := ∑ i ∈ Ico 1 q, φ (carry q (slope q a b) d i)*t^i
  have top : φ (carry q (slope q a b) d q) = -φ d := by simp [carry]
  have e : form q (a:R) b A B 1 t =
      (A:R)/a * (a+b*t^q) + a*(u + φ (carry q (slope q a b) d q)*t^q) := by
    rw [form,one_pow,mul_one,interior nz b d,top]
    change (A:R) + B*t^q + a*u = _
    have na : (a:R) ≠ 0 := scalar nz
    dsimp only [d]
    linear_combination -t^q*h - (div_mul_cancel₀ (A:R) na)
  rw [e,add_div,mul_div_cancel_right₀ _ nt,part,sum_Ico_succ_top hq.out.one_le]
  rw [denom nz b t]
  rw [add_right_inj]
  exact mul_div_mul_left _ _ (scalar (R:=R) nz)

#print axioms scalar
#print axioms interior
#print axioms denom
#print axioms evaluation

end
end Proofs.Beal.VariableOrbitOddEvaluation
