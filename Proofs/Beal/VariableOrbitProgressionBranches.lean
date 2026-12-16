module

public import Proofs.Beal.VariableOrbitProgressionCount
public import Proofs.Beal.VariableDiagonalSieve
import Mathlib.Tactic

/-! # The exact local sieves needed at every lift of negative one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionBranches
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableScalarLift
open VariableOrbitProgressionExceptions (pred diagonal)
open VariableDiagonalSieve (Tests DiagonalSieve)
open VariableSlopeSieve (RamifiedSieve)
open VariableRealFactor (delta)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
  {K : Type*} [Field K] [NumberField K] {z : K} (hz : IsPrimitiveRoot z p)
  (large : 2<q) (cls : (p:ZMod q)= -1)
local notation "R" => ZMod (q^2)
local notation "F" => (2:R)^(q-1)

def Necessary (q : ℕ) : Prop :=
  ((2:ZMod (q^2))^(q-1)=1 → DiagonalSieve hz q) ∧
  ((p:ZMod (q^2))= -1 → RamifiedSieve hz q 1) ∧
  ((p:ZMod (q^2))= -(((2:ZMod (q^2))^(q-1))^2) → RamifiedSieve hz q (4-delta hz))

include large cls

omit hp in
theorem equal : EqualException p q 0 ↔ F=1 := by
  simp only [EqualException,pow_zero,one_pow,mul_one]
  rw [pow_right_comm]
  constructor
  · intro h
    have a := diagonal large cls
    rw [pow_right_comm (2:R) (p-1),h,one_mul] at a
    by_contra ne
    exact VariableOrbitProgressionCount.distinct large ne (congrArg Neg.neg a)
  intro e
  rw [e,one_pow]

theorem criterion : Tests hz q ↔ Necessary hz q := by
  have ax : AxisException p q ↔ (p:R)= -1 :=
    VariableOrbitProgressionExceptions.axis large cls
  have ram : EqualException p q 1 ↔ (p:R)= -(F^2) := by
    simp only [EqualException,pow_one]
    exact VariableOrbitProgressionExceptions.ramified large cls
  constructor
  · intro t
    exact ⟨fun e => t.diagonal ((equal large cls).mpr e),fun e => t.axis (ax.mpr e),
      fun e => t.ramified (ram.mpr e)⟩
  rintro ⟨d,a,b⟩
  exact ⟨hq.out.coprime_iff_not_dvd.mpr (pred large cls),fun e => d ((equal large cls).mp e),
    fun e => a (ax.mp e),fun e => b (ram.mp e)⟩

#print axioms equal
#print axioms criterion

end
end Proofs.Beal.VariableOrbitProgressionBranches
