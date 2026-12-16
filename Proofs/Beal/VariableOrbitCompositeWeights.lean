module

public import Proofs.Beal.VariableOrbitCompositeProjection
import Mathlib.Tactic

/-! # Combining translated class relations against an inverse on the odd part -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeWeights
open Finset
noncomputable section
set_option maxHeartbeats 850000

variable {I G : Type*} [CommGroup I] [Fintype I] [CommGroup G]
    (f : I → G) (W L : I → ℕ)

theorem translate :
    (∏ b : I, (∏ i : I, f (b*i⁻¹)^W i)^L b) =
    ∏ j : I, f j ^ (∑ i : I, W i * L (j*i)) := by
  simp_rw [←prod_pow_eq_pow_sum,←prod_pow,pow_mul]
  conv_lhs => rw [prod_comm]
  conv_rhs => rw [prod_comm]
  apply prod_congr rfl
  intro i _
  exact Fintype.prod_equiv (Equiv.mulRight i⁻¹)
    (fun b => (f (b*i⁻¹)^W i)^L b) (fun j => (f j^W i)^L (j*i))
    (fun b => by simp)

variable [DecidableEq I] {q : ℕ}

theorem fixed (s : I) (kill : ∀ j, f j^q=1)
    (rel : ∀ b : I, ∏ i : I, f (b*i⁻¹)^W i=1)
    (test : ∀ j : I, ((∑ i : I, W i * L (j*i)) + (if j=s then 1 else 0)) ≡
      (if j=1 then 1 else 0) [MOD q]) : f s=f 1 := by
  have e := (translate f W L).symm
  simp only [rel,one_pow,prod_const_one] at e
  have eq := congrArg (fun a : I → G => ∏ j, a j) (funext (fun j =>
    pow_eq_pow_of_modEq (test j) (kill j)))
  have pite (x : G) (P : Prop) [Decidable P] :
      x^(if P then (1:ℕ) else 0) = if P then x else 1 := by split <;> simp
  simp only [pow_add,prod_mul_distrib,e,one_mul,pite,prod_ite_eq',mem_univ,ite_true] at eq
  exact eq

theorem trivial (s : I) (odd : Odd q) (kill : ∀ j, f j^q=1)
    (neg : f s = (f 1)⁻¹) (rel : ∀ b : I, ∏ i : I, f (b*i⁻¹)^W i=1)
    (test : ∀ j : I, ((∑ i : I, W i * L (j*i)) + (if j=s then 1 else 0)) ≡
      (if j=1 then 1 else 0) [MOD q]) : f 1=1 := by
  have same := (fixed f W L s kill rel test).symm.trans neg
  have sqr : f 1^2=1 := by rw [sq]; exact eq_inv_iff_mul_eq_one.mp same
  rw [←orderOf_eq_one_iff,←Nat.dvd_one,←odd.coprime_two_right]
  exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (kill 1)) (orderOf_dvd_of_pow_eq_one sqr)

#print axioms translate
#print axioms fixed
#print axioms trivial
end
end Proofs.Beal.VariableOrbitCompositeWeights
