module

public import Proofs.Beal.VariableSplitTorsion
import Mathlib.Tactic

/-! # The signed character on fixed branch classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectBranch
open VariableCover VariableSplitStable
noncomputable section

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} [Fact q.Prime] [odd : Fact (Odd q)]
    {d β : k} [IsDedekindDomain (Cover q d)]
local notation "J" => ClassGroup (Cover q d)

theorem branch (hb : β^2 = d) (ne : β ≠ 0) (power : ∃ z : k, z^q = (2*β)^2) :
    VariableSplitSigned.signedCharacter q hb ne (generator q β hb) = 1 := by
  obtain ⟨u,hu,eq⟩ := VariableSplitTorsion.signed_generator (q:=q) hb ne
  obtain ⟨z,hz⟩ := power
  rw [eq]
  apply (QuotientGroup.eq_one_iff _).mpr
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne q)] at hz
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero ne) hz.symm
  let a := Units.mk0 (-(z⁻¹)) (neg_ne_zero.mpr (inv_ne_zero nz))
  refine ⟨a,?_⟩
  change a^q=u
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,hu]
  change (-z⁻¹)^q = _
  rw [odd.out.neg_pow,inv_pow,hz]

/-- This includes both signs of the branch ordinate and arbitrary
integral powers of their classes. -/
theorem trivial (r : k) (hr : IsPrimitiveRoot r q) (hb : β^2 = d)
    (ne : β ≠ 0) (power : ∃ z : k, z^q = (2*β)^2)
    {P : J} (fix : rotateClass r hr.pow_eq_one P = P) :
    VariableSplitSigned.signedCharacter q hb ne P = 1 := by
  obtain ⟨n,h⟩ := VariableSplitTorsion.fixed_power r hr hb ne P fix
  rw [h,map_zpow,branch hb ne power,one_zpow]

#print axioms branch
#print axioms trivial
end
end Proofs.Beal.VariableOrbitProjectBranch
