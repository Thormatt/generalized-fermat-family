module

public import Proofs.Beal.VariableDetection
import Mathlib.Tactic

/-! # Virtual elements inverted by complex conjugation at prime conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTopClass
open NumberField VariableCover VariableLocalization VariableDetection VariableExclusion
noncomputable section

variable {p q : ℕ} [NeZero p] {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {p} ℚ B]
local notation "cc" => AlgEquiv.toRingEquiv (IsCMField.complexConj B)

/-- The ratio of a unit and its complex conjugate lies in the torsion
subgroup, whose order is 2p at odd prime conductor. -/
theorem torsion (odd : Odd p) (u : (𝓞 B)ˣ) :
    (relative cc u)^(2*p) = 1 := by
  let τ := IsCMField.unitsMulComplexConjInv B u
  have ht : τ.val^(2*p) = 1 := by
    have eq := Units.pow_torsionOrder_eq_one B τ.property
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p),
      ite_eq_right (Nat.not_even_iff_odd.mpr odd)] at eq
    exact eq
  have h : relative cc u = asUnit B τ.val := by
    apply Units.ext
    rw [relative_val]
    change (u:B) / cc (u:B) =
      ((u * (IsCMField.unitsComplexConj B u)⁻¹ : (𝓞 B)ˣ) : B)
    rw [Units.val_mul, map_mul, div_eq_mul_inv]
    congr 1
    exact (map_units_inv (algebraMap (𝓞 B) B) (IsCMField.unitsComplexConj B u)).symm
  rw [h,← map_pow,ht,map_one]

variable [NeZero q] [ho : Fact (Odd q)]

theorem trivial (odd : Odd p) (cop : q.Coprime p)
    (classes : VariableQuotient.NoInvertedClasses q B)
    {x : Bˣ} (adm : Admissible q cc x) : powerClass q x = 1 := by
  obtain ⟨u,hu⟩ := relative_representative cc classes x adm
  have gcd := ho.out.coprime_two_right.mul_right cop
  rw [hu, ← orderOf_eq_one_iff, ← Nat.dvd_one, ← gcd]
  refine Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (VariableKernel.classes_exponent _))
    (orderOf_dvd_of_pow_eq_one ?_)
  change (powerClass q (relative cc u))^(2*p) = 1
  rw [← map_pow, torsion odd, map_one]

#print axioms trivial

end
end Proofs.Beal.VariableOrbitRayTopClass
