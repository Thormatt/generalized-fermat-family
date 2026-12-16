module

public import Proofs.Beal.VariableOrbitCMAbelian
public import Proofs.Beal.VariableOrbitCMSplit
public import Proofs.Beal.VariableOrbitCMOddValues
public import Proofs.Beal.VariableOrbitCMNumerator
import Mathlib.Tactic

/-! # Relative CM class number via the primitive odd Bernoulli factors at p and pq -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCMFormula
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField
open VariableAwayFields (Range)
open VariableOrbitRankSubfield (F)
open VariableOrbitRankCriterion (D numerator)
open VariableOrbitCMSelection (selected)
open VariableOrbitZeta (primitiveL)
open VariableOrbitParity (primitiveBernoulli)
open scoped Classical VariableOrbitCMField
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 9500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)

theorem quotient : dedekindZeta_residue (F E h) =
    dedekindZeta_residue (D E h) * ∏ χ ∈ selected h, ‖primitiveL χ 1‖ := by
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := IsAbelianGalois.tower_bot ℚ (F E h) E
  let _ := IsAbelianGalois.tower_bot ℚ (D E h) E
  have sq : Squarefree (p*q) :=
    (Nat.squarefree_mul ((Nat.coprime_primes hp.out hq.out).mpr h.ne.symm)).mpr
      ⟨hp.out.squarefree,hq.out.squarefree⟩
  rw [VariableOrbitCMAbelian.residue (F E h) E sq,VariableOrbitCMAbelian.residue (D E h) E sq]
  convert VariableOrbitCMSplit.product E h (fun χ => ‖primitiveL χ 1‖) using 1 <;>
    congr 3 <;> exact Subsingleton.elim _ _

variable [ho : Fact (Odd q)]
include ho

theorem scaled :
    Real.sqrt (|(discr (F E h) : ℝ)| / |(discr (D E h) : ℝ)|) *
      dedekindZeta_residue (F E h) =
      dedekindZeta_residue (D E h) * Real.pi ^ ((p-1)*(q-1)/4) *
        ∏ χ ∈ selected h, ‖primitiveBernoulli χ‖ := by
  have eq : |(discr (F E h) : ℝ)| = |(discr (D E h) : ℝ)| *
      ((∏ χ ∈ selected h, χ.conductor : ℕ) : ℝ) := by
    rw [←Int.cast_abs,←Int.cast_abs,←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast VariableOrbitCMOddProduct.ratio h E
  have ne : |(discr (D E h) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _))
  rw [eq,mul_div_cancel_left₀ _ ne,quotient,mul_left_comm,
    VariableOrbitCMOddValues.scaled, mul_assoc]

theorem class_number :
    (2:ℝ)^((p-1)*(q-1)/4) * classNumber (F E h) =
      (classNumber (D E h):ℝ) * (∏ χ ∈ selected h, ‖primitiveBernoulli χ‖) *
        Units.torsionOrder (F E h) * IsCMField.indexRealUnits (F E h) :=
  VariableOrbitCMResidue.formula E h (scaled E h)

theorem criterion {a b : ℕ} (pos : 0<b)
    (value : (∏ χ ∈ selected h, ‖primitiveBernoulli χ‖) = (a:ℝ)/b) (k : ℕ) :
    q^k ∣ numerator E h ↔ q^k ∣ a / a.gcd b :=
  VariableOrbitCMNumerator.criterion E h pos (by rw [←value]; exact scaled E h) k

#print axioms quotient
#print axioms class_number
#print axioms criterion

end
end Proofs.Beal.VariableOrbitCMFormula
