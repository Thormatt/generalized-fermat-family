module

public import Proofs.Beal.VariableOrbitProjectInterpolation
public import Proofs.Beal.VariableOrbitProjectSystem
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # Weighted polynomial interpolation in the reduced system -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectAffine
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectVandermonde VariableOrbitProjectInterpolation
open Finset Polynomial
variable {g : ℕ} {K : Type*} [Field K]

abbrev M (g : ℕ) (R : Type*) [CommRing R] := MvPolynomial (All g) R

section
variable (R : Type*) [CommRing R]

def E (i : Fin g) : (M g R)[X] :=
  ∑ b : Block g, C (MvPolynomial.X (.inl (b,i))) * X ^ (power b)

def U (i : Fin g) : M g R := MvPolynomial.X (.inr (.inr (.inr ()),i))

def symbols (b : Block g) : (M g R)[X] :=
  ∑ j : Fin g, C (MvPolynomial.X (.inr (b,j))) * X ^ j.val

def even (l : Fin (g+1)) : (M g R)[X] := symbols R (.inl l)
def odd : Fin (g+1) → (M g R)[X] :=
  Fin.lastCases 0 (fun l => symbols R (.inr (.inl l)))

@[simp] theorem odd_last : odd R (Fin.last g) = 0 := by simp [odd]
@[simp] theorem odd_cast (l : Fin g) : odd R l.castSucc = symbols R (.inr (.inl l)) := by
  simp [odd]

end

theorem block_coeff {A : Type*} [CommRing A] (v : Block g → A) (b : Block g) :
    (∑ t : Block g, C (v t) * X ^ (power t)).coeff (power b) = v b := by
  rw [finsetSum_coeff,sum_eq_single b]
  · simp
  · intro j _ ne
    have neq : power b ≠ power j := fun e => ne (powers.injective (Fin.ext e.symm))
    simp [neq]
  simp

theorem E_coeff (R : Type*) [CommRing R] (i : Fin g) (b : Block g) :
    (E R i).coeff (power b) = MvPolynomial.X (.inl (b,i)) :=
  block_coeff (A:=M g R) (fun j => MvPolynomial.X (.inl (j,i))) b

def first (d : Fin g → K) (i : Fin g) : (M g K)[X] :=
  C (MvPolynomial.C (d i)) * E K i - X^2

theorem first_coeff (α H : Fin g → K) (c : K) (d W : Fin g → K)
    (i : Fin g) (b : Block g) :
    (first d i).coeff (power b) = affine α H c d W (.inl (b,i)) := by
  simp only [first,coeff_sub,coeff_C_mul,E_coeff,coeff_X_pow,affine,Fintype.sum_sum_type]
  by_cases e : power b = 2 <;> simp [offset,full,e,sub_eq_add_neg,add_comm,apply_ite MvPolynomial.C]

private theorem right_affine (α H : Fin g → K) (c : K) (d W : Fin g → K)
    (i : Fin g) (b : Block g) :
    affine α H c d W (.inr (b,i)) =
      MvPolynomial.C (offset W (.inr (b,i))) +
        ∑ j : Fin g, MvPolynomial.C (part α H c b i j) * MvPolynomial.X (.inr (b,j)) := by
  simp only [affine,Fintype.sum_sum_type,full,map_zero,zero_mul,sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type,sum_eq_single b]
  · simp [entry]
  · intro b' _ ne
    simp [entry,Ne.symm ne]
  simp

private theorem weighted_eval (α H : Fin g → K) (l : ℕ) (i : Fin g) (b : Block g) :
    ∑ j : Fin g, MvPolynomial.C (weighted α H l i j) *
        (MvPolynomial.X (.inr (b,j)) : M g K) =
      (MvPolynomial.C (H i))^(g+1-l) * (symbols K b).eval (MvPolynomial.C (α i)) := by
  simp only [symbols,weighted,eval_finsetSum,eval_C_mul,eval_X_pow,
    map_mul,map_pow,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem affine_even (α H : Fin g → K) (c : K) (d W : Fin g → K)
    (i : Fin g) (l : Fin (g+1)) :
    affine α H c d W (.inr (.inl l,i)) =
      (MvPolynomial.C (H i))^(g+1-l.val) * (even K l).eval (MvPolynomial.C (α i)) := by
  rw [right_affine]
  simpa only [offset,part,map_zero,zero_add,even] using weighted_eval α H l.val i (.inl l)

theorem affine_odd (α H : Fin g → K) (c : K) (d W : Fin g → K)
    (i : Fin g) (l : Fin g) :
    affine α H c d W (.inr (.inr (.inl l),i)) =
      (MvPolynomial.C (H i))^(g+1-l.val) * (odd K l.castSucc).eval (MvPolynomial.C (α i)) := by
  rw [right_affine,odd_cast]
  simpa only [offset,part,map_zero,zero_add] using weighted_eval α H l.val i (.inr (.inl l))

theorem affine_top (α H : Fin g → K) (c : K) (d W : Fin g → K) (i : Fin g) :
    affine α H c d W (.inr (.inr (.inr ()),i)) =
      -(MvPolynomial.C (W i) - MvPolynomial.C c * U K i) := by
  rw [right_affine]
  simp [U,offset,part,sub_eq_add_neg,add_comm,apply_ite MvPolynomial.C]

open VariableOrbitProjectSystem (row)

private theorem row_split {A : Type*} [CommRing A] (V H : A) (B D : Fin (g+1) → A)
    (zero : D (Fin.last g) = 0) :
    row V H B D =
    (∑ l : Fin (g+1), (H ^ (g+1-l.val) * B l) * V^(2*l.val)) +
    ∑ l : Fin g, (H ^ (g+1-l.val) * D l.castSucc) * V^(2*l.val+1) := by
  simp only [row,mul_add,Finset.sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    ring
  rw [Fin.sum_univ_castSucc,zero]
  simp only [mul_zero,add_zero,Fin.val_castSucc]
  refine sum_congr rfl fun l _ => ?_
  ring

def second (α H : Fin g → K) (c : K) (W : Fin g → K) (i : Fin g) : (M g K)[X] :=
  row X (C (MvPolynomial.C (H i)))
    (fun l => C ((even K l).eval (MvPolynomial.C (α i))))
    (fun l => C ((odd K l).eval (MvPolynomial.C (α i)))) -
      C (MvPolynomial.C (W i) - MvPolynomial.C c * U K i) * X^(2*g+1)

theorem second_eq (α H : Fin g → K) (c : K) (d W : Fin g → K) (i : Fin g) :
    second α H c W i =
    ∑ b : Block g, C (affine α H c d W (.inr (b,i))) * X^(power b) := by
  rw [second,row_split _ _ _ _ (by simp)]
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,show (default : Unit) = () by rfl]
  simp only [power,affine_even,affine_odd,affine_top,map_pow,map_mul,map_neg,
    sub_eq_add_neg,add_assoc]
  congr 1
  congr 1
  exact (neg_mul (C (MvPolynomial.C (W i) + -(MvPolynomial.C c * U K i)))
    (X^(2*g+1) : (M g K)[X])).symm

theorem second_coeff (α H : Fin g → K) (c : K) (d W : Fin g → K)
    (i : Fin g) (b : Block g) :
    (second α H c W i).coeff (power b) = affine α H c d W (.inr (b,i)) := by
  rw [second_eq α H c d,block_coeff]

#print axioms block_coeff
#print axioms E_coeff
#print axioms first_coeff
#print axioms affine_even
#print axioms affine_odd
#print axioms affine_top
#print axioms second_eq
#print axioms second_coeff

end
end Proofs.Beal.VariableOrbitProjectAffine
