module

public import Proofs.Beal.VariableOrbitRankOrbit
public import Proofs.Beal.VariableOrbitJacobiLinear
public import Proofs.Beal.VariableOrbitRayOddConvolution
import Mathlib.Tactic

/-! # Cancellation and inversion for signed exponential sums

The translated rows are valued in the residue extension. Its additive
group is killed by q, exactly the hypothesis needed by the certificate.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankFourier
noncomputable section

open Finset VariableOrbitRayOrbitSum
open VariableOrbitJacobiLinear (Certificate combine)
open VariableOrbitRayOddConvolution (orthogonal)
set_option maxHeartbeats 1000000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K I : Type*} [Field K] {w : K}
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

omit hq in
theorem cancel (two : (2:K) ≠ 0) (qzero : (q:K) = 0)
    {L : ℕ → ℕ} (base : Certificate q (-1:U) L) (f : P → K)
    (odd : ∀ x, f (-x) = -f x)
    (h : ∀ b : U, ∑ i : U, ((i:P).val:K) * f ((b:P)*(i:P)) = 0) (x : P) :
    f x = 0 := by
  have eq : f x = -f x := by
    by_cases z : x = 0
    · simpa [z] using (odd 0)
    let u : U := Units.mk0 x z
    let F : U → Multiplicative K := fun i => Multiplicative.ofAdd (f (x * ((i⁻¹:U):P)))
    have kill (i : U) : F i ^ q = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow,nsmul_eq_mul,qzero,zero_mul,toAdd_one]
    have rel (b : U) : ∏ i : U, F (b*i⁻¹)^(i:P).val = 1 := by
      apply Multiplicative.toAdd.injective
      simpa only [F,toAdd_prod,toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,toAdd_one,
        mul_inv,inv_inv,Units.val_mul,mul_assoc,Units.val_mk0,u] using h (u*b⁻¹)
    have e := congrArg Multiplicative.toAdd (combine F kill rel _ base)
    simp only [toAdd_mul,F,toAdd_ofAdd,neg_neg,inv_one,inv_neg,Units.val_neg,
      Units.val_one,mul_one,mul_neg_one,odd] at e
    apply mul_left_cancel₀ two
    rw [two_mul,two_mul]
    exact e
  apply mul_left_cancel₀ two
  rw [two_mul,mul_zero]
  exact eq_neg_iff_add_eq_zero.mp eq

variable [Fintype I]

def wave (w : K) (x : I → P) (c : I → K) (b : P) : K :=
  ∑ i, c i * (phase w (b*x i) - phase w (b*(-x i)))

theorem odd (w : K) (x : I → P) (c : I → K) (b : P) :
    wave w x c (-b) = -wave w x c b := by
  simp [wave,neg_mul,←sum_neg_distrib,←mul_neg,neg_sub]

theorem isolate (hw : IsPrimitiveRoot w p) (x : I → P) (c : I → K)
    (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j) (i : I) :
    (∑ b : P, wave w x c b * phase w (b*(-x i))) = c i * (p:K) := by
  classical
  simp only [wave,sum_mul,mul_assoc,sub_mul,←add hw.pow_eq_one,←mul_add,
    ←sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [←mul_sum,sum_sub_distrib,orthogonal hw,sub_eq_zero]
  have ne (j : I) : -x j ≠ x i := fun eq => op i j eq.symm
  simp [ne,inj.eq_iff,mul_ite]

theorem recover (hw : IsPrimitiveRoot w p) (np : (p:K) ≠ 0)
    (x : I → P) (c : I → K) (inj : Function.Injective x) (op : ∀ i j, x i ≠ -x j)
    (zero : ∀ b, wave w x c b = 0) (i : I) : c i = 0 := by
  have e := isolate hw x c inj op i
  simp only [zero,zero_mul,sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right np

#print axioms cancel
#print axioms odd
#print axioms isolate
#print axioms recover

end
end Proofs.Beal.VariableOrbitRankFourier
