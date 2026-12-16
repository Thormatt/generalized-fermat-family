module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Cyclic products as simultaneous evaluations in ordinary semirings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCyclicProduct
open Finset
noncomputable section

variable {n : ℕ} [NeZero n]
local notation "V" => ZMod n → ℕ

def cyclic (u v : V) (k : ZMod n) : ℕ := ∑ i, u i * v (k-i)

theorem bound {u v : ZMod n → ℕ} {a b : ℕ} (hu : ∀ i, u i ≤ a)
    (hv : ∀ i, v i ≤ b) (k : ZMod n) : cyclic u v k ≤ n * (a*b) := by
  calc
    _ ≤ ∑ _i : ZMod n, a*b :=
      sum_le_sum fun i _ => Nat.mul_le_mul (hu i) (hv (k-i))
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_id]

variable {R : Type*} [CommSemiring R]

/-- Evaluate at any element whose n-th power is one. -/
def value (x : R) (u : V) : R := ∑ i, (u i : R) * x^i.val

theorem add (x : R) (u v : V) : value x (u+v)=value x u+value x v := by
  simp only [value,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]

theorem period {x : R} (hx : x^n=1) (i j : ZMod n) :
    x^(i+j).val=x^i.val * x^j.val := by
  rw [ZMod.val_add,←pow_add]
  conv_rhs => rw [←Nat.mod_add_div (i.val+j.val) n,pow_add,pow_mul,hx,one_pow,mul_one]

theorem mul {x : R} (hx : x^n=1) (u v : V) :
    value x (cyclic u v)=value x u * value x v := by
  simp only [value,cyclic,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,←Equiv.sum_comp (Equiv.addLeft i)
    (fun k : ZMod n => (u i:R) * v (k-i) * x^k.val)]
  refine sum_congr rfl fun j _ => ?_
  rw [show (Equiv.addLeft i) j=i+j from rfl,add_sub_cancel_left,period hx]
  ring

theorem reduce_cast {q : ℕ} (zero : (q:R)=0) (k : ℕ) : ((k%q:ℕ):R) = (k:R) := by
  conv_rhs => rw [←Nat.mod_add_div k q,Nat.cast_add,Nat.cast_mul,zero,zero_mul,add_zero]

theorem one {q : ℕ} (zero : (q:R)=0) (x : R) {u : ZMod n → ℕ}
    (h : ∀ i, u i%q=if i=0 then 1 else 0) : value x u=1 := by
  unfold value
  have e (i : ZMod n) : (u i:R)=if i=0 then 1 else 0 := by
    rw [←reduce_cast zero,h,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  simp only [e,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,ZMod.val_zero,pow_zero]

#print axioms bound
#print axioms mul
#print axioms one
end
end Proofs.Beal.VariableOrbitCyclicProduct
