module

public import Proofs.Beal.VariableOrbitUniversalShift
import Mathlib.Tactic

/-! # Cross multiplication for two small powers of a shift root -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelBase
noncomputable section

open Finset Polynomial
open VariableCusp (Branch)
open VariableOrbitSweepVisibility (weight exponent)
open VariableOrbitRayShiftScalar (scalar)
open VariableOrbitUniversalShift (row)

/-- The part independent of p, with X replaced by X^a. -/
def part (q : ℕ) (br : Branch) (a : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ Ico 1 q, C (weight q br i : ZMod q) * X^(exponent q br i * a)

/-- The factor multiplying the unknown scalar. -/
def den (q a : ℕ) : (ZMod q)[X] := 1 - X^(2*q*a)

def cross (q : ℕ) [Fact q.Prime] (br : Branch) (a b : ℕ) : (ZMod q)[X] :=
  part q br a * den q b - part q br b * den q a

theorem limits {q i : ℕ} (br : Branch) (hi : i ∈ Ico 1 q) :
    i ≤ exponent q br i ∧ exponent q br i < 2*q := by
  obtain ⟨_,lt⟩ := mem_Ico.mp hi
  unfold exponent
  split_ifs <;> omega

theorem value {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] [Algebra (ZMod q) K]
    (p a : ℕ) (br : Branch) (w : K) :
    aeval (w^a) (row p q br) = aeval w (part q br a) +
      algebraMap (ZMod q) K (scalar p q br : ZMod q) * aeval w (den q a) := by
  simp only [row,part,den,map_add,map_sum,map_mul,map_pow,map_sub,map_one,aeval_C,
    aeval_X,pow_mul']

#print axioms limits
#print axioms value

end
end Proofs.Beal.VariableOrbitCancelBase
