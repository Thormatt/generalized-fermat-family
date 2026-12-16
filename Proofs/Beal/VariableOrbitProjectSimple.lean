module

public import Proofs.Beal.VariableOrbitProjectRoots
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! # The translated roots are distinct and simple in the residue field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectSimple
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset VariableOrbitProjectRoots
variable {R K : Type*} [CommRing R] [Field K] {ξ : R} {red : R →+* K}
    {g : ℕ}

/-- The quotient q / (1-ξ)^(q-1), defined without division. -/
def scale (ξ : R) (g : ℕ) := ∏ i ∈ range (2*g), -root ξ (i+1)

theorem ramification [IsDomain R] (hξ : IsPrimitiveRoot ξ (2*g+1)) :
    ((2*g+1:ℕ):R) = (1-ξ)^(2*g) * scale ξ g := by
  have e (i : ℕ) : (1-ξ)*(-root ξ (i+1)) = 1-ξ^(i+1) := by
    rw [← translate ξ (i+1)]
    ring
  rw [Nat.cast_add,Nat.cast_one,← hξ.prod_one_sub_pow_eq_order,scale]
  simp_rw [← e]
  rw [prod_mul_distrib,prod_const,card_range]

theorem digit (one : red ξ = 1) (n : ℕ) : red (root ξ n) = -(n:K) := by
  simp [root,one]

theorem char [IsDomain R] [hp : Fact (2*g+1).Prime]
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (one : red ξ = 1) : CharP K (2*g+1) := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).2
  have ne : 2*g≠0 := by have := hp.out.two_le; omega
  simpa only [_root_.map_natCast,_root_.map_mul,_root_.map_pow,_root_.map_sub,
    map_one,one,sub_self,zero_pow ne,zero_mul] using congrArg red (ramification hξ)

variable [CharP K (2*g+1)]

theorem digit_inj (one : red ξ = 1) {i j : ℕ} (hi : i < 2*g+1) (hj : j < 2*g+1)
    (e : red (root ξ i) = red (root ξ j)) : i = j := by
  rw [digit one,digit one,neg_inj] at e
  exact CharP.natCast_injOn_Iio K (2*g+1) hi hj e

theorem inj (one : red ξ = 1) :
    Function.Injective (fun i : Fin g => red (root ξ i.val)) := by
  intro i j e
  exact Fin.ext (digit_inj (g:=g) one (by omega) (by omega) e)

theorem scale_ne (one : red ξ = 1) : red (scale ξ g) ≠ 0 := by
  rw [scale,map_prod]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  rw [map_neg,neg_ne_zero]
  have lt := mem_range.mp hi
  intro h
  have e : i+1=0 := digit_inj (g:=g) one (by omega) (by omega) (by simpa using h)
  omega

theorem simple (one : red ξ = 1) (i : Fin g) :
    red ((G ξ g * H ξ g).derivative.eval (root ξ i.val)) ≠ 0 := by
  let S := (range (2*g+1)).erase i.val
  let V : R[X] := -∏ j ∈ S, (X-C (root ξ j))
  have fac : G ξ g * H ξ g = (X-C (root ξ i.val))*V := by
    rw [product,mul_neg]
    exact congrArg Neg.neg (mul_prod_erase _
      (fun j => X-C (root ξ j)) (mem_range.mpr (by omega : i.val < 2*g+1))).symm
  rw [fac,derivative_mul,eval_add,eval_mul,eval_mul]
  have val : red (V.eval (root ξ i.val)) ≠ 0 := by
    unfold V
    rw [eval_neg,eval_prod,map_neg,map_prod,neg_ne_zero]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    rw [eval_sub,eval_X,eval_C,map_sub,sub_ne_zero]
    exact fun e => ne (digit_inj (g:=g) one (mem_range.mp mem) (by omega) e.symm)
  simpa using val

theorem live (one : red ξ = 1) (i : Fin g) :
    red ((H ξ g).eval (root ξ i.val)) ≠ 0 := by
  have h := simple one i
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_G,zero_mul,add_zero,map_mul] at h
  exact right_ne_zero_of_mul h

#print axioms ramification
#print axioms digit
#print axioms char
#print axioms digit_inj
#print axioms inj
#print axioms scale_ne
#print axioms simple
#print axioms live

end
end Proofs.Beal.VariableOrbitProjectSimple
