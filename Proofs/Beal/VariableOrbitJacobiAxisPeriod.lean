module

public import Proofs.Beal.VariableOrbitJacobiAxisFold
import Mathlib.Tactic

/-! # Separating the Frobenius cycle from the ordinary square sums -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisPeriod
open Finset
open VariableOrbitJacobiAxisProfile (vector packet pulse)
open VariableOrbitJacobiAxisFold (score folded)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6400

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def squares (N : ℕ) (x : P) : ℤ :=
  ∑ t ∈ range N, if x=(t:P) then (t:ℤ)^2 else 0

def delta (N : ℕ) (x : P) : ℤ := squares N (-x)-squares N x

theorem one (x : P) : packet q 1 x=(delta q x:Q) := by
  rw [delta,Int.cast_sub,squares,squares,Int.cast_sum,Int.cast_sum,←sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [pulse,mul_one,neg_eq_iff_eq_neg,mul_sub,mul_ite,mul_one,mul_zero,
    Int.cast_ite,Int.cast_pow,Int.cast_natCast,Int.cast_zero]

omit hq in
theorem move {a : P} (ha : a≠0) (x : P) : packet q a x=packet q 1 (x/a) := by
  simp only [packet,pulse,mul_one,div_eq_iff ha,neg_mul]

theorem period [NeZero d] (per : IsPrimitiveRoot (q:P) d) (x : P) :
    score q d x = ∑ j ∈ range d, (delta q (x/(q:P)^j):Q) := by
  rw [←folded per,vector]
  refine sum_congr rfl fun j _ => ?_
  rw [move (pow_ne_zero j (per.ne_zero (NeZero.ne d))),one]

#print axioms one
#print axioms move
#print axioms period
end
end Proofs.Beal.VariableOrbitJacobiAxisPeriod
