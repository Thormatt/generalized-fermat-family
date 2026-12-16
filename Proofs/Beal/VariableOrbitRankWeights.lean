module

public import Proofs.Beal.VariableOrbitRankWeight
import Mathlib.Tactic

/-! # Distinct weights contribute independently to the size of the radical group -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankWeights
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000
variable [hq : Fact q.Prime] {I : Type*} (T : U →* U)

theorem separate (a : I → ℕ) (dist : Function.Injective (fun i => (a i : ZMod q)))
    (ann : ∀ x : U, x^q=1) (s : Finset I) (f : I → U)
    (eig : ∀ i, T (f i)=(f i)^(a i))
    (rel : ∏ i ∈ s, f i = 1) : ∀ i ∈ s, f i=1 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j s out ih =>
    let g (i : I) := T (f i) / f i ^ a j
    have ge (i : I) : T (g i)=(g i)^(a i) := by
      unfold g
      rw [map_div,map_pow,div_pow,show T (T (f i)) = T (f i) ^ a i by rw [eig i,map_pow,eig i],
        eig i,pow_right_comm (f i) (a i) (a j)]
    have r : ∏ i ∈ s, g i=1 := by
      have h : ∏ i ∈ insert j s, g i=1 := by
        unfold g
        rw [prod_div_distrib,←map_prod,prod_pow,rel,map_one,one_pow,div_self']
      have gj : g j=1 := by unfold g;rw [eig,div_self']
      rwa [prod_insert out,gj,one_mul] at h
    have d := ih g ge r
    have t (i : I) (hi : i ∈ s) : f i=1 := by
      have dif : (a i:ZMod q) ≠ (a j:ZMod q) := fun h => out ((dist h) ▸ hi)
      have e := div_eq_one.mp (d i hi)
      rw [eig] at e
      exact VariableOrbitRankWeight.separate (ann _) e dif
    rw [prod_insert out,prod_eq_one t,mul_one] at rel
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact rel
    exact t _ h

theorem inject [Fintype I] (a : I → ℕ) (dist : Function.Injective (fun i => (a i : ZMod q)))
    (ann : ∀ x : U, x^q=1) (V : I → Set U)
    (eig : ∀ i, ∀ x ∈ V i, T x=x^(a i)) :
    Function.Injective (fun f : ∀ i, ↥(V i) => ∏ i, (f i).val) := by
  intro f g eqn
  have rel : ∏ i, ((f i).val / (g i).val)=1 := by
    rw [prod_div_distrib,div_eq_one]
    exact eqn
  have h := separate T a dist ann univ (fun i => (f i).val / (g i).val)
    (fun i => by rw [map_div,div_pow,eig _ _ (f i).property,eig _ _ (g i).property]) rel
  funext i
  exact Subtype.ext (div_eq_one.mp (h _ (mem_univ _)))

#print axioms inject

end
end Proofs.Beal.VariableOrbitRankWeights
