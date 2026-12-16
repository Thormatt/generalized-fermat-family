module

public import Proofs.Beal.VariableOrbitCMReal
public import Proofs.Beal.VariableOrbitCMTorsion
public import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Tactic

/-! # Relative residue with the full regulator and torsion factors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMResidue
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F θ₀)
open VariableOrbitRankCriterion (D realField)
open scoped VariableOrbitCMField
open scoped VariableOrbitCMReal

private theorem normalize {X Y w I A C P U V B : ℝ} (r m : ℕ)
    (hx : 0<X) (hy : 0<Y) (hw : 0<w) (hi : 0<I) (hp : 0<P) (hc : 0<C)
    (eq : r+1=m) (ratio : A/C=2^r*I⁻¹)
    (res : Real.sqrt (X/Y) * ((2*P)^m*A*U/(w*Real.sqrt X)) =
      (2^m*C*V/(2*Real.sqrt Y))*P^m*B) :
    2^m*U=V*B*w*I := by
  have ha := (div_eq_iff hc.ne').mp ratio
  have hx' := Real.sqrt_pos.mpr hx
  have hy' := Real.sqrt_pos.mpr hy
  subst m
  rw [Real.sqrt_div hx.le,ha,mul_pow] at res
  field_simp at res
  rw [pow_succ]
  linarith only [res]

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
variable [ho : Fact (Odd q)]
include ho

theorem formula {B : ℝ} (e : Real.sqrt (|(discr (F E h) : ℝ)| / |(discr (D E h) : ℝ)|) *
      dedekindZeta_residue (F E h) =
      dedekindZeta_residue (D E h) * Real.pi ^ ((p-1)*(q-1)/4) * B) :
    (2:ℝ)^((p-1)*(q-1)/4) * classNumber (F E h) =
      (classNumber (D E h):ℝ) * B * Units.torsionOrder (F E h) *
        IsCMField.indexRealUnits (F E h) := by
  have hi : 0 < IsCMField.indexRealUnits (F E h) := by
    rcases IsCMField.indexRealUnits_eq_one_or_two (F E h) with hx | hx <;> omega
  have ratio := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv (F E h)
  rw [← VariableOrbitCMReal.regulator E h] at ratio
  rw [dedekindZeta_residue_def,dedekindZeta_residue_def,
    IsTotallyComplex.nrRealPlaces_eq_zero (F E h), IsTotallyReal.nrComplexPlaces_eq_zero (D E h),
    VariableOrbitCMReal.real_places, VariableOrbitCMReal.complex_places,
    VariableOrbitCMTorsion.real_two (D E h), Nat.cast_ofNat,
    pow_zero, pow_zero, one_mul, mul_one] at e
  exact normalize _ _ (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero (F E h))))
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero (D E h))))
    (Nat.cast_pos.mpr (Units.torsionOrder_pos _)) (Nat.cast_pos.mpr hi)
    Real.pi_pos (Units.regulator_pos _) (VariableOrbitCMReal.rank E h) ratio e

#print axioms formula

end
end Proofs.Beal.VariableOrbitCMResidue
