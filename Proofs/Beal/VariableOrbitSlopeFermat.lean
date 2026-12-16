module

public import Proofs.Beal.VariableOrbitSlopeCarry
public import Proofs.Beal.VariableOrbitSweepSlopeLift
import Mathlib.Tactic

/-! # The normalized slope's Fermat digit is an explicit polynomial

The zeroth column is t - t^q plus its interior sum. Hence the digit
(t^q - t) / q has the same sign as that sum.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeFermat
open Polynomial Finset VariableCrossBuckets VariableOrbitSweepSlopeLift
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCarry (δ)
noncomputable section
set_option maxHeartbeats 1150000

def interior (p q : ℕ) {S : Type*} [CommRing S] (x : S) (k : ℕ) :=
  (if k%p=0 then (↑(q.choose k/q : ℕ):S)*(x^(k+1)-x^(q-k)) else 0) +
  (if (k+q)%p=0 then (↑(q.choose k/q : ℕ):S)*(x^k-x^(q-k+1)) else 0)

def D (p q : ℕ) : (ZMod q)[X] := ∑ k ∈ Ico 1 q, interior p q X k

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

omit hp in
theorem scaled (p : ℕ) (t : R) {k : ℕ} (hk : k ∈ Ico 1 q) :
    (q:R)*interior p q t k=term p q t k := by
  obtain ⟨pos,lt⟩ := mem_Ico.mp hk
  have eq := Nat.mul_div_cancel' (hq.out.dvd_choose_self (show k≠0 by omega) lt)
  unfold interior term
  rw [mul_add]
  split_ifs <;> simp only [←mul_assoc,←Nat.cast_mul,eq,mul_zero]

omit hp hq in
theorem eval (p : ℕ) (t : R) :
    (D p q).eval (π q t)=π q (∑ k ∈ Ico 1 q, interior p q t k) := by
  rw [D,eval_finsetSum,map_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold interior
  split_ifs <;> simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_natCast,eval_zero,
    map_add,map_mul,map_sub,map_pow,map_natCast,map_zero]

theorem digit (ne : q≠p) (po : Odd p) {t : R} (z : bucket p q t 0=0) :
    δ q t=(D p q).eval (π q t) := by
  rw [eval]
  apply VariableOrbitSlopeCarry.read
  rw [VariableOrbitSweepSlopeLift.split ne po] at z
  rw [mul_sum,sum_congr rfl (fun k hk => scaled p t hk)]
  linear_combination -z

#print axioms scaled
#print axioms eval
#print axioms digit

end
end Proofs.Beal.VariableOrbitSlopeFermat
