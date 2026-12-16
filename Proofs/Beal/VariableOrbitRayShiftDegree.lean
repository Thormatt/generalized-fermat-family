module

public import Proofs.Beal.VariableOrbitRayShiftCount
import Mathlib.Tactic

/-! # Visibility from a large signed Frobenius orbit

It suffices to have q ≤ ord_p(q²) for both infinity shifts and
the axis, with no assumption on full transitivity.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayShiftDegree
open Finset Polynomial VariableSplitWitt
open VariableOrbitRayShiftBinomial VariableOrbitRayShiftCount
open VariableOrbitRayShiftInfinity
open VariableCusp (Branch)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800

variable {K : Type*} [Field K] {q : ℕ}

def numerator (q : ℕ) (a : K) : K[X] :=
  (∑ i ∈ Ico 1 q, C ((entry q i:K)*((-1:K)^i-1))*X^i) +
  (∑ i ∈ Ico 1 q, C ((entry q i:K)*((-1:K)^i+1))*X^(i+q)) +
  (C a-C a*X^(2*q))

theorem num_eval (a x : K) : (numerator q a).eval x = F q a x := by
  simp only [VariableOrbitRayShiftInfinity.expand,VariableOrbitRayShiftFourier.value,id_eq,pow_zero,mul_one,
    numerator,eval_add,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem degree (a : K) : (numerator q a).natDegree ≤ 2*q := by
  unfold numerator
  apply (natDegree_add_le ..).trans
  apply max_le
  · apply (natDegree_add_le ..).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := (mem_Ico.mp hi).2;omega)
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := (mem_Ico.mp hi).2;omega)
  · exact (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_C_mul_X_pow_le a _))

variable [hq : Fact q.Prime] [CharP K q]

theorem nonzero (odd : Odd q) (a : K) : numerator q a ≠ 0 := by
  intro zero
  have e := congrArg (fun f : K[X] => f.coeff 1) zero
  have lt := hq.out.one_lt
  dsimp only [numerator] at e
  simp only [finsetSum_coeff,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C,coeff_zero,
    show 1≠2*q by omega,show (1:ℕ)≠0 by decide,ite_false,
    show ∀ i : ℕ, 1≠i+q from fun _ => by omega,sum_const_zero,
    add_zero,sub_zero] at e
  rw [sum_ite_eq_of_mem _ _ _ (mem_Ico.mpr ⟨le_rfl,lt⟩),pow_one] at e
  have nc : (entry q 1:K)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff K q]
    exact entry_nonzero (mem_Ico.mpr ⟨le_rfl,lt⟩)
  have nt : (2:K)≠0 := by
    have t := VariableOrbitRayShiftDouble.two_ne (K:=K) odd
    rw [map_ofNat] at t;exact t
  exact nt (by linear_combination -((mul_eq_zero.mp e).resolve_left nc))

variable {p : ℕ} [hp : Fact p.Prime] [Finite K] {w : K}
    (h : VariableAwayFields.Range p q) (odd : Odd q) (hw : IsPrimitiveRoot w p)
    (br : Branch)

theorem infinity (off : br≠.axis) (large : q≤d p q) : Shift h br odd hw := by
  let a : K := correction p q br
  apply by_degree h odd hw br (numerator q a) (nonzero odd a) (a:=1)
    (fun e => e.ne_one hp.out.one_lt rfl) _ _ ((degree a).trans (by omega))
  · rw [num_eval,F,one_pow,one_pow,neg_one odd]
    ring
  · intro v hv no
    rw [num_eval]
    exact (test h odd hv br off).mp no

theorem all (large : q≤d p q) : Shift h br odd hw := by
  by_cases e : br=.axis
  · subst br
    exact axis h odd hw (by omega)
  · exact infinity h odd hw br e large

#print axioms nonzero
#print axioms degree
#print axioms infinity
#print axioms all
end
end Proofs.Beal.VariableOrbitRayShiftDegree
