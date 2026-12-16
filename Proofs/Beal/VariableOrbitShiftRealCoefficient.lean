module

public import Proofs.Beal.VariableOrbitShiftRealCarry
public import Proofs.Beal.VariableOrbitShiftRealSum
import Mathlib.Tactic

/-! # A real mixed Jacobi coefficient for arbitrary primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftRealCoefficient
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt)
open VariableOrbitCompositeMixed (lower)
open VariableOrbitUniversalCut (scale label)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

open VariableOrbitShiftRealLabel (mark cell hit)
open VariableOrbitShiftRealSum (weight first double constant)
open VariableOrbitShiftRealCarry (fixed half)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitBernoulliReal (real)

variable (h : p≠q)

/-- Projecting to the first tame character. -/
def C (k i : U) : Q :=
  ∑ v : V, if pair h (i,v) ∈ lower (pair h (k,1)) then (v:Q)⁻¹ else 0

def correction : Q := ∑ b : V, (half b:Q) * weight h b

theorem change_index (k i : U) :
    C h k i = ∑ b : V, (mark (cell h i b ∈ lower (pair h (k,1))) : Q)*weight h b := by
  rw [C,←Equiv.sum_comp (Equiv.mulLeft (scale h)) (fun v : V =>
    if pair h (i,v) ∈ lower (pair h (k,1)) then (v:Q)⁻¹ else 0)]
  apply sum_congr rfl
  intro b _
  change (if cell h i b ∈ lower (pair h (k,1)) then weight h b else 0) = _
  unfold mark
  split <;> simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul]

theorem formula (odd : Odd q) {k l : U} (adj : (l:P)=1+k) (i : U) :
    C h k i = 2*(row p q (q-1)).coeff (l*i) - (row p q (q-1)).coeff (k*i)
      - (row p q (q-1)).coeff i - correction h := by
  rw [change_index,←real h]
  simp only [VariableOrbitShiftRealCarry.split h odd adj,Int.cast_sub,Int.cast_add,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,first,double h odd]
  rw [←mul_sum,constant h odd,mul_zero]
  unfold correction
  ring

#print axioms change_index
#print axioms formula

end
end Proofs.Beal.VariableOrbitShiftRealCoefficient
