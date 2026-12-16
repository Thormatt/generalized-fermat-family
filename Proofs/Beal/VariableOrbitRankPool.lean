module

public import Proofs.Beal.VariableOrbitRankSplit
public import Proofs.Beal.VariableOrbitRankWeights
import Mathlib.Tactic

/-! # Use one finite radical subgroup for the entire product over division layers -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankPool
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
variable {b : ℕ} (T : U →* U) (B : Subgroup U)

def V (q b i : ℕ) : Set U := {u | u∈B ∧ T u=u^(b^(q-1-i))}

theorem finite (fin : Finite B) (q b i : ℕ) : Finite (V T B q b i) :=
  Finite.of_injective (fun u : V T B q b i => (⟨u.val,u.property.1⟩ : B))
    (fun _ _ e => Subtype.ext (congrArg (fun v : B => v.val) e))

theorem count [Fact q.Prime] (gen : orderOf (b:ZMod q)=q-1) (ann : ∀ u : U, u^q=1)
    (fin : Finite B) :
    (∏ i ∈ range (q-1), Nat.card (V T B q b i)) ≤ Nat.card B := by
  let I := Fin (q-1)
  let a (i : I) := b^(q-1-i.val)
  have dist : Function.Injective (fun i : I => (a i:ZMod q)) := by
    intro i j e
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_contra ne
    exact VariableOrbitRankWeight.distinct gen
      (by omega : 0 < q-1-i.val) (by omega) (by omega : 0 < q-1-j.val) (by omega)
      (by omega) e
  let Y (i : I) := V T B q b i.val
  let f (v : ∀ i, ↥(Y i)) : B :=
    ⟨∏ i, (v i).val,B.prod_mem (fun i _ => (v i).property.1)⟩
  have inj : Function.Injective f := by
    intro x y eqn
    exact VariableOrbitRankWeights.inject T a dist ann Y
      (fun _ _ h => h.2) (congrArg Subtype.val eqn)
  have total := Nat.card_le_card_of_injective f inj
  rw [Nat.card_pi] at total
  rw [←Fin.prod_univ_eq_prod_range (fun i => Nat.card (V T B q b i))]
  exact total

#print axioms count

end
end Proofs.Beal.VariableOrbitRankPool
