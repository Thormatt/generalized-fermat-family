module

public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Factoring the cyclotomic chart without inverting the uniformizer -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectRoots
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial Finset
variable {R : Type*} [CommRing R] {g q : ℕ} {ξ : R}

def root (ξ : R) (n : ℕ) := -∑ j ∈ range n, ξ^j

@[simp] theorem root_zero (ξ : R) : root ξ 0 = 0 := by simp [root]

theorem translate (ξ : R) (n : ℕ) : 1+(1-ξ)*root ξ n = ξ^n := by
  rw [root,mul_neg,← neg_mul,neg_sub,mul_geom_sum]
  ring

def G (ξ : R) (g : ℕ) : R[X] := ∏ i : Fin g, (X-C (root ξ i.val))
def H (ξ : R) (g : ℕ) : R[X] := -∏ i : Fin (g+1), (X-C (root ξ (g+i.val)))

theorem product (ξ : R) (g : ℕ) :
    G ξ g * H ξ g = -∏ i ∈ range (2*g+1), (X-C (root ξ i)) := by
  rw [G,H,mul_neg,Fin.prod_univ_eq_prod_range (fun i => X-C (root ξ i)),
    Fin.prod_univ_eq_prod_range (fun i => X-C (root ξ (g+i))),show 2*g+1=g+(g+1) by omega,
    prod_range_add (fun i => X-C (root ξ i)) g (g+1)]

theorem G_monic (ξ : R) (g : ℕ) : (G ξ g).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem G_degree [Nontrivial R] (ξ : R) (g : ℕ) : (G ξ g).natDegree = g := by
  rw [G,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem eval_G (ξ : R) (i : Fin g) : (G ξ g).eval (root ξ i.val) = 0 := by
  rw [G,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem eval_root (ξ : R) (i : Fin g) : (G ξ g * H ξ g).eval (root ξ i.val) = 0 := by
  rw [eval_mul,eval_G,zero_mul]

variable [IsDomain R]

theorem split (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) :
    X^q - 1 = ∏ i ∈ range q, (X-C (ξ^i)) := by
  simpa only [C_1,mul_one] using X_pow_sub_C_eq_prod hξ hq (one_pow q)

theorem factor (hξ : IsPrimitiveRoot ξ (2*g+1)) :
    C (1-ξ)^(2*g+1)*(G ξ g * H ξ g) = 1 - (1+C (1-ξ)*X)^(2*g+1) := by
  let A : R[X] := 1+C (1-ξ)*X
  have eq := congrArg (fun P : R[X] => P.comp A) (split (by omega) hξ)
  simp only [sub_comp,pow_comp,X_comp,one_comp,Polynomial.prod_comp,C_comp] at eq
  have step (i : ℕ) : A-C (ξ^i) = C (1-ξ) * (X-C (root ξ i)) := by
    rw [← translate ξ i,map_add,map_mul,map_one]
    unfold A
    ring
  simp only [step,prod_mul_distrib,prod_const,card_range] at eq
  rw [product,mul_neg,← eq,neg_sub]

#print axioms translate
#print axioms product
#print axioms G_monic
#print axioms G_degree
#print axioms eval_G
#print axioms eval_root
#print axioms split
#print axioms factor

end
end Proofs.Beal.VariableOrbitProjectRoots
