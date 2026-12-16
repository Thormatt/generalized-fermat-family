module

public import Proofs.Beal.VariableOrbitCancelClosure
public import Proofs.Beal.VariableOrbitCancelRoots
public import Proofs.Beal.VariableOrbitCancelSum
public import Proofs.Beal.VariableOrbitCancelLow
import Mathlib.Tactic

/-! # A uniform estimate for all left primes sharing a fixed right prime -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelUniform
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open scoped Classical
open VariableOrbitCancelTail (Wide)
open VariableOrbitReverseReduction (Shift)
open VariableOrbitCancelSum (total)
variable {X v q : ℕ} [Fact q.Prime]

theorem sharp (large : 2<q) (S : Finset ℕ) :
    X * #{p ∈ S | Wide X v p q ∧ ¬ Shift p q} ≤
      v^7 * (3*q*v^5*(v^5+1)*(v^5+2)) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _
    (VariableOrbitCancelSum.sharp (q:=q) (v^5)))
  refine VariableOrbitCancelRoots.bound (VariableOrbitCancelSum.ne large (v^5)) _ ?_
  intro p hp
  obtain ⟨_,⟨pr,_,_,_,ne,small,lo,wide⟩,bad⟩ := mem_filter.mp hp
  let _ : Fact p.Prime := pr
  obtain ⟨br,a,b,pos,lt,le,z,prim,zero⟩ :=
    VariableOrbitCancelClosure.witness ne small wide bad
  exact ⟨pr,lo,z,prim,VariableOrbitCancelSum.zero pos lt le zero⟩

theorem tight (large : 2<q) (le : q≤X) (pos : 1≤v) (S : Finset ℕ) :
    #{p ∈ S | Wide X v p q ∧ ¬ Shift p q} ≤ 18*v^22 := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<X)
  have h : 1 ≤ v^5 := one_le_pow₀ pos
  calc
    _ ≤ _ := sharp large S
    _ ≤ v^7 * (3*X*v^5*(2*v^5)*(3*v^5)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
        (by omega)) (by omega))
    _ = X * (18*v^22) := by ring

theorem bound (large : 2<q) (le : q≤X) (pos : 1≤v) (S : Finset ℕ) :
    #{p ∈ S | Wide X v p q ∧ ¬ Shift p q} ≤ 96*v^22 :=
  (tight large le pos S).trans (Nat.mul_le_mul_right _ (by decide))

#print axioms sharp
#print axioms tight
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelUniform
