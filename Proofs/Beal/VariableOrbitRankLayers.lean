module

public import Proofs.Beal.VariableOrbitRankEndpoint
import Mathlib.Tactic

/-! # Count successive division layers by encoding each fiber using one representative -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankLayers
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open scoped Classical
open VariableOrbitRankFiltration (F W)
variable {q i n m : ℕ} {G J L C A U : Type*}
  [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A] [CommGroup U]
set_option maxHeartbeats 1700000

section
variable {S T : Type*} [Nonempty S]

theorem fiber (f : S → T) (e : S → C) (ie : Function.Injective e)
    (V : Set C) (h : ∀ x y, f x=f y → e x / e y ∈ V) :
    Nonempty (S ↪ T × V) := by
  let rep (x : S) := Function.invFun f (f x)
  have same (x : S) : f x = f (rep x) := (Function.invFun_eq (f:=f) ⟨x,rfl⟩).symm
  refine ⟨⟨fun x => (f x,⟨e x / e (rep x),h x (rep x) (same x)⟩),?_⟩⟩
  intro x y eqn
  have t : f x = f y := congrArg Prod.fst eqn
  have r : rep x = rep y := congrArg (Function.invFun f) t
  have c : e x / e (rep x) = e y / e (rep y) := congrArg (fun z : T × V => z.2.val) eqn
  rw [r,div_eq_mul_inv,div_eq_mul_inv] at c
  exact ie (mul_right_cancel c)
end

theorem product (S T : ℕ → Type*) (last : Subsingleton (S n))
    (fin : ∀ i < n, Finite (T i))
    (step : ∀ i < n, Nonempty (S i ↪ T i × S (i+1))) :
    Finite (S 0) ∧ Nat.card (S 0) ≤ ∏ i ∈ range n, Nat.card (T i) := by
  let w (k : ℕ) := ∏ i ∈ range k, Nat.card (T i)
  have bound (j : ℕ) (hj : j ≤ n) : Finite (S j) ∧ Nat.card (S j) * w j ≤ w n := by
    induction hj using Nat.decreasingInduction with
    | self =>
      refine ⟨inferInstance,?_⟩
      have b := Nat.card_le_card_of_injective (fun _ : S n => ()) (fun _ _ _ => last.elim ..)
      simpa using Nat.mul_le_mul_right (w n) b
    | of_succ j hj ih =>
      obtain ⟨ft,le⟩ := ih
      obtain ⟨f⟩ := step j hj
      let _ := fin j hj
      refine ⟨Finite.of_injective f f.injective,?_⟩
      have b := Nat.card_le_card_of_injective f f.injective
      rw [Nat.card_prod] at b
      have z : w (j+1) = w j * Nat.card (T j) := prod_range_succ _ j
      refine (Nat.mul_le_mul_right _ b).trans (le_trans ?_ le)
      rw [z]
      exact le_of_eq (by ring)
  simpa [w] using bound 0 (Nat.zero_le n)

#print axioms product

end
end Proofs.Beal.VariableOrbitRankLayers
