module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-! # Clearing the distinct linear denominators of a column -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeClear
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1150000

variable {K : Type*} [Field K] {p d : ℕ}

def poly (p d : ℕ) (f : ℕ → K) : K[X] :=
  ∑ a ∈ range d, C (f a) * ∏ b ∈ (range d).erase a, (X+C ((p*b:ℕ):K))

theorem small (p : ℕ) (pos : 0<d) (f : ℕ → K) : (poly p d f).natDegree<d := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt pos (by decide : 0<1))
  apply natDegree_sum_le_of_forall_le
  intro a ha
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_add_C,sum_const,card_erase_of_mem ha,card_range,smul_eq_mul,mul_one,le_refl]

theorem read (p d : ℕ) (f : ℕ → K) (x : K) :
    (poly p d f).eval x =
      ∑ a ∈ range d, f a * ∏ b ∈ (range d).erase a, (x+((p*b:ℕ):K)) := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]

theorem clear {f g : ℕ → K} {z x : K}
    (nz : ∀ a<d, x+((p*a:ℕ):K)≠0)
    (eq : (∑ a ∈ range d, (z*f a - g a)/(x+((p*a:ℕ):K))) = 0) :
    z * (poly p d f).eval x = (poly p d g).eval x := by
  rw [read,read,←sub_eq_zero,mul_sum,←sum_sub_distrib]
  have e := congrArg (· * (∏ b ∈ range d, (x+((p*b:ℕ):K)))) eq
  rw [zero_mul,sum_mul] at e
  refine (sum_congr rfl ?_).trans e
  intro a ha
  rw [←mul_prod_erase (range d) (fun b => x+((p*b:ℕ):K)) ha,
    ←mul_assoc (_ / _),div_mul_cancel₀ _ (nz a (mem_range.mp ha))]
  ring

#print axioms small
#print axioms clear

end
end Proofs.Beal.VariableOrbitSlopeClear
