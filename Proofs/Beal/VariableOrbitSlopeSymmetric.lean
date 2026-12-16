module

public import Proofs.Beal.VariableOrbitSlopeChebyshev
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Norm from unit residues to trace coordinates

For x = u + u⁻¹ one has F(u) = a(x) − u⁻¹ b(x). The product with
F(u⁻¹) is a² − xab + b², with a,b obtained from two adjacent shifts of U.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeSymmetric
open Finset Polynomial
open VariableOrbitSlopeChebyshev (U trace)
noncomputable section
set_option maxHeartbeats 1200000

theorem monomial_value {K : Type*} [Field K] {u : K} (nz : u≠0) (j : ℕ) :
    (U (j+1)).eval (trace u)-u⁻¹*(U j).eval (trace u)=u^j := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [U,eval_sub,eval_mul,eval_X,pow_succ]
    unfold VariableOrbitSlopeChebyshev.trace at ih ⊢
    linear_combination u*ih + (U j).eval (u+u⁻¹)*(mul_inv_cancel₀ nz)

variable {q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q

def block (f : (ZMod q)[X]) (r : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ f.support, C (f.coeff i)*U (i%(q-1)+r)

def norm (f : (ZMod q)[X]) : (ZMod q)[X] :=
  let a := block f 1
  let b := block f 0
  a^2-X*a*b+b^2

theorem period {u : Q} (nz : u≠0) (i : ℕ) : u^(i%(q-1))=u^i := by
  have a : u^i=u^(i%(q-1))*(u^(q-1))^(i/(q-1)) := by
    rw [←pow_mul,←pow_add,Nat.mod_add_div]
  simpa only [ZMod.pow_card_sub_one_eq_one nz,one_pow,mul_one] using a.symm

theorem value {u : Q} (nz : u≠0) (f : Q[X]) :
    (block f 1).eval (trace u)-u⁻¹*(block f 0).eval (trace u)=f.eval u := by
  conv_rhs => rw [eval_eq_sum,Polynomial.sum]
  rw [block,block,eval_finsetSum,eval_finsetSum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_mul,eval_C,Nat.add_zero (i%(q-1)),mul_left_comm (u⁻¹),←mul_sub,
    monomial_value nz,period nz]

theorem formula {u : Q} (nz : u≠0) (f : Q[X]) :
    (norm f).eval (trace u)=f.eval u*f.eval (u⁻¹) := by
  have eq : trace (u⁻¹)=trace u := by unfold VariableOrbitSlopeChebyshev.trace;rw [inv_inv,add_comm]
  have h := value (inv_ne_zero nz) f
  rw [inv_inv,eq] at h
  rw [←value nz f,←h]
  simp only [norm,eval_add,eval_sub,eval_mul,eval_pow,eval_X]
  unfold VariableOrbitSlopeChebyshev.trace
  linear_combination -((block f 0).eval (u+u⁻¹))^2*(mul_inv_cancel₀ nz)

#print axioms monomial_value
#print axioms period
#print axioms value
#print axioms formula

end
end Proofs.Beal.VariableOrbitSlopeSymmetric
