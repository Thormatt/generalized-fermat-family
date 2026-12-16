module

public import Proofs.Beal.VariableOrbitReverseSplit
public import Proofs.Beal.VariableOrbitReverseBase
import Mathlib.Tactic

/-! # A simultaneous split endpoint theorem beyond the finite conductor table -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseEndpoints
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitReverseRange (limit Initial initial)
open VariableOrbitJacobiInfinite (Pass)
open VariableOrbitJacobiAxisFold (score)
variable {p q k : ℕ} [Fact p.Prime]

theorem endpoints [hq : Fact q.Prime] (large : 2<p) (pos : 1≤k) (high : limit p k<q)
    (degree : Odd (orderOf (q:ZMod p)))
    (axis : ∃ y : ZMod p, score q (orderOf (q:ZMod p)) y ≠ 0) : Pass p q := by
  obtain ⟨lt,odd,cop,⟨W,test⟩,inf,cl⟩ := VariableOrbitReverseBase.fixed large pos high
  exact ⟨hq,lt,odd,cop,⟨W,test⟩,
    (VariableOrbitJacobiAxisTest.criterion lt.ne odd rfl test).mpr axis,inf degree,cl⟩

theorem split [Fact q.Prime] (large : 2<p) (pos : 1≤k) (high : limit p k<q)
    (cls : (q:ZMod p)=1) : Pass p q ∧ Initial p q k := by
  have lt := (VariableOrbitReverseBase.fixed large pos high).1
  exact ⟨endpoints large pos high (by rw [cls,orderOf_one];exact odd_one)
    ⟨1,VariableOrbitReverseSplit.visible large lt cls⟩,initial large high⟩

theorem infinite (large : 2<p) (pos : 1≤k) :
    {q : ℕ | ∃ _ : Fact q.Prime, (q:ZMod p)=1 ∧ Pass p q ∧ Initial p q k}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨q,gt,pr,cls⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one : IsUnit (1:ZMod p)) (max N (limit p k))
  let _ : Fact q.Prime := ⟨pr⟩
  exact ⟨q,⟨⟨pr⟩,cls,split large pos (by omega) cls⟩,by omega⟩

#print axioms endpoints
#print axioms split
#print axioms infinite

end
end Proofs.Beal.VariableOrbitReverseEndpoints
