module

public import Proofs.Beal.VariableOrbitRayUnitDual
import Mathlib.Tactic

/-! # Short recurrence witnesses on the folded real rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayAuxPolynomial
open Finset NumberField VariableUnits VariableRealFactor
open VariableOrbitRayUnitEquation (index Common)
noncomputable section
set_option maxHeartbeats 800000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p

/-- Log contribution of the real unit word at a translated place. -/
def W (v : P → Q) (e : Word p q) (a : P) :=
  ∑ i, e i * (v (a * index i) - v a)

/-- Evaluate a coefficient list on the translates of a row. -/
def eval (g : P) {m : ℕ} (R : Fin m → Q) (v : P → Q) (a : P) :=
  ∑ i, R i * v (a*g^i.val)

/-- The polynomial identity R*w=A*v on the cyclic labels, with both
polynomials vanishing at one. No primitive root assumption is necessary. -/
structure Recurrence (v w : P → Q) (g : P) {m n : ℕ}
    (R : Fin m → Q) (A : Fin n → Q) : Prop where
  nonzero : g ≠ 0
  total : ∑ i, R i = 0
  balance : ∑ i, A i = 0
  transfer : ∀ a, a ≠ 0 → eval g R w a = eval g A v a

variable {m n : ℕ} {v w : ZMod p → ZMod q} {g : ZMod p}
    {R : Fin m → ZMod q} {A : Fin n → ZMod q} {e : Word p q}

theorem commute (g : P) (R : Fin m → Q) (v : P → Q) (e : Word p q) (a : P) :
    eval g R (W v e) a = W (eval g R v) e a := by
  simp only [eval, W, mul_sum, ←sum_sub_distrib, ←mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_right_comm a (g^j.val) (index i), mul_left_comm]

theorem transport (rec : Recurrence v w g R A) (e : Word p q) (a : P) (ha : a≠0) :
    eval g R (W w e) a = eval g A (W v e) a := by
  rw [commute,commute]
  refine sum_congr rfl fun i _ => ?_
  rw [rec.transfer _ (mul_ne_zero ha (VariableOrbitRayUnitDual.nonzero i)),rec.transfer a ha]

theorem recurrence (rec : Recurrence v w g R A) (first : Common v e)
    (a : P) (ha : a ≠ 0) : eval g R (W w e) a = 0 := by
  obtain ⟨c,hc⟩ := first
  rw [transport rec e a ha]
  calc
    _ = ∑ i, A i * c := sum_congr rfl fun i _ =>
      congrArg (A i * ·) (hc _ (mul_ne_zero ha (pow_ne_zero _ rec.nonzero)))
    _ = 0 := by rw [←sum_mul,rec.balance,zero_mul]

theorem window (rec : Recurrence v w g R A) (first : Common v e)
    (a : P) (ha : a ≠ 0) (y : P → Q) (c : Q)
    (agree : ∀ i : Fin m, y (a*g^i.val) = W w e (a*g^i.val) + c) :
    eval g R y a = 0 := by
  unfold eval
  simp only [agree,mul_add,sum_add_distrib]
  rw [←sum_mul,rec.total,zero_mul,add_zero]
  exact recurrence rec first a ha

#print axioms recurrence
#print axioms window

end
end Proofs.Beal.VariableOrbitRayAuxPolynomial
