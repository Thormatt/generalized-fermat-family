module

public import Proofs.Beal.VariableOrbitCancelIndex
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-! # Each exceptional left prime uses a disjoint orbit of roots -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelRoots
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Polynomial
open scoped Classical
variable {q p : ℕ} [hq : Fact q.Prime]
local notation "L" => AlgebraicClosure (ZMod q)

theorem orbit [hp : Fact p.Prime] {f : (ZMod q)[X]} (nz : f ≠ 0)
    {w : L} (hw : IsPrimitiveRoot w p) (zero : aeval w f = 0) :
    orderOf (q : ZMod p) ≤ #{z ∈ (f.aroots L).toFinset | orderOf z = p} := by
  let g := fun i : ℕ => w^(q^i)
  rw [←card_range (orderOf (q : ZMod p))]
  refine card_le_card_of_injOn g ?_ ?_
  · intro i _
    have prim := hw.map_of_injective (iterateFrobenius L q i).injective
    rw [iterateFrobenius_def] at prim
    exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (mem_aroots.mpr
      ⟨nz,VariableOrbitCancelIndex.along zero i⟩),prim.eq_orderOf.symm⟩
  intro i hi j hj e
  apply (IsPrimitiveRoot.orderOf (q:ZMod p)).pow_inj (mem_range.mp hi) (mem_range.mp hj)
  change w^(q^i) = w^(q^j) at e
  rw [pow_eq_pow_mod (q^i) hw.pow_eq_one,pow_eq_pow_mod (q^j) hw.pow_eq_one] at e
  have a : q^i ≡ q^j [MOD p] :=
    hw.pow_inj (Nat.mod_lt _ hp.out.pos) (Nat.mod_lt _ hp.out.pos) e
  rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at a

theorem bound {X B : ℕ} {f : (ZMod q)[X]} (nz : f ≠ 0) (S : Finset ℕ)
    (bad : ∀ p ∈ S, ∃ _ : Fact p.Prime, X ≤ B*orderOf (q:ZMod p) ∧
      ∃ w : L, IsPrimitiveRoot w p ∧ aeval w f = 0) :
    X*S.card ≤ B*f.natDegree := by
  let R := (f.aroots L).toFinset
  have size : R.card ≤ f.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ?_
    exact (Polynomial.card_roots' (f.map (algebraMap (ZMod q) L))).trans
      (Polynomial.natDegree_map_le)
  calc
    X*S.card = ∑ _p ∈ S, X := by simp [mul_comm]
    _ ≤ ∑ p ∈ S, B * #{z ∈ R | orderOf z = p} := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨pr,h,w,prim,zero⟩ := bad p hp
      let _ : Fact p.Prime := pr
      exact h.trans (Nat.mul_le_mul_left _ (orbit nz prim zero))
    _ ≤ B*f.natDegree := by
      rw [←mul_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ ((card_filter_le ..).trans size)

#print axioms orbit
#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelRoots
