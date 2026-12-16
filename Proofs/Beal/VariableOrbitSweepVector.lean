module

public import Proofs.Beal.VariableOrbitSweepFold
public import Proofs.Beal.VariableOrbitRayUnitRows
import Mathlib.Tactic

/-! # Checking the packed inverse-index row once per coordinate -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepVector
open VariableOrbitSweepDigit
open VariableOrbitRayUnitFold (vector)
open VariableOrbitRayUnitRows (vec)
set_option maxHeartbeats 1000000

def inverse (p i : ℕ) : ℕ := if i=0 then 0 else i^(p-2)%p

def test (p q base code row i : ℕ) : Bool :=
  digit p base code (inverse p i) % q == lookup q row i

def valid (p q base code row : ℕ) : Bool :=
  all (test p q base code row) p

noncomputable section
variable {p q base code row : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem fermat (x : ZMod p) : (x⁻¹).val = inverse p x.val := by
  by_cases e : x=0
  · simp [inverse,e]
  have w : x^(p-2) = x⁻¹ := by
    apply mul_left_cancel₀ e
    rw [mul_inv_cancel₀ e,←pow_succ',show p-2+1=p-1 by have := hp.out.two_le;omega,
      ZMod.pow_card_sub_one_eq_one e]
  rw [inverse,ite_eq_right ((ZMod.val_ne_zero _).mpr e),←ZMod.val_natCast,
    Nat.cast_pow,ZMod.natCast_zmod_val,w]

theorem sound (h : Equation p q base code) (ok : valid p q base code row) :
    vector (data h) = vec p q (lookup q row) := by
  funext x
  have e := each (f:=test p q base code row) ok x.val_lt
  rw [test,beq_iff_eq] at e
  rw [coordinate,fermat,vec,←e,ZMod.natCast_mod]

#print axioms fermat
#print axioms sound

end
end Proofs.Beal.VariableOrbitSweepVector
